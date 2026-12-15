import VerifiedTalmud.Catalog
/-! 40b:9–10. Fix a mixed claim and assume all conditions other than the extent and object of admission are met. Track the extension of an existing oath to a contested land component only. -/
namespace Talmud.PartialAdmissionAndTheLandClaim
open Catalog

def paragraph9 : List String := ["ת\"ש", "טענו", "כלים", "וקרקעות", "והודה", "בכלים", "וכפר", "בקרקעות", "בקרקעות", "וכפר", "בכלים", "פטור", "הודה", "במקצת", "קרקע", "פטור", "במקצת", "כלים", "חייב", "טעמא", "דכלים", "וקרקעות", "דקרקע", "לאו", "בת", "שבועה", "היא", "הא", "כלים", "וכלים", "דומיא", "דכלים", "וקרקעות", "חייב"]
def paragraph10 : List String := ["ה\"ה", "דאפילו", "כלים", "וכלים", "נמי", "פטור", "והא", "קמשמע", "לן", "דהודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות", "מאי", "קמ\"ל", "זוקקין", "תנינא", "זוקקין", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהן", "הא", "עיקר", "ההיא", "אגב", "גררא", "נסבה"]

def words : List String := paragraph9 ++ paragraph10
inductive Admission where | allVessels | allLand | partLand | partVessels deriving DecidableEq
abbrev oath (a : Admission) := a == .partVessels
abbrev reachesLand (a : Admission) (contested : Bool) := oath a && contested

theorem textualCase (a : Admission) :
    ((words.drop 4).take 8 = ["והודה", "בכלים", "וכפר", "בקרקעות", "בקרקעות", "וכפר", "בכלים", "פטור"] ∧
     (words.drop 12).take 7 = ["הודה", "במקצת", "קרקע", "פטור", "במקצת", "כלים", "חייב"]) ∧
    (oath a = true ↔ a ∉ [Admission.allVessels, .allLand, .partLand]) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Admission) (c : Bool) :
    ((words.drop 43).take 7 = ["דהודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות"] ∧
     (words.drop 54).take 8 = ["זוקקין", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהן"]) ∧
    (reachesLand a c = true ↔ a = .partVessels ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.PartialAdmissionAndTheLandClaim
