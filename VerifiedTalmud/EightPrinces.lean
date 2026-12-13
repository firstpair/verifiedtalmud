import VerifiedTalmud.Catalog
import VerifiedTalmud.ShepherdCircle
/-! Sukkah 52b:13. SOURCE: the eight princes. MODEL: keep Messiah as
a role without a catalog identification. Compare the named entries to the
shepherds without assuming that a role has a distinct historical bearer. -/
namespace Talmud.EightPrinces
open Catalog

def entries : List (Option Person) :=
  [some «jesse»,some «king-saul»,some «samuel-(prophet)»,some «amos»,some «zephaniah»,some «zedekiah»,none,some «elijah»]
def identified := entries.filterMap id

theorem count : entries.length = 8 ∧ identified.length = 7 ∧ identified.Nodup := by decide

theorem opening : entries.take 3 = [some «jesse»,some «king-saul»,some «samuel-(prophet)»] := by decide

theorem closing : entries.drop 5 = [some «zedekiah»,none,some «elijah»] := by decide

theorem apart (p : Person) (h : p ∈ identified) : p ∉ ShepherdCircle.group := by
  simp [identified,entries] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem distinctFather : «jesse» ∈ identified ∧ «king-david» ∉ identified := by decide

end Talmud.EightPrinces
