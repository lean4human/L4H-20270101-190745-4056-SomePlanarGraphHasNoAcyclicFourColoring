import Target
import Octa.Plane

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨Fin 6, inferInstance, octa, octa_plane, octa_not_palette⟩
