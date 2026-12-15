import VerifiedTalmud.Catalog
/-! 15b:2–3. Use the portion of the enhanced value exceeding the debt in the two endpoint cases. Assume the debt covers at least the land. Hold the same land and gain fixed and reduce the debt to the unimproved value. -/
namespace Talmud.ShmuelAndTheValueOfImprovement
open Catalog

def paragraph2 : List String := ["והא", "מעשים", "בכל", "יום", "וקא", "מגבי", "שמואל", "אפי'", "בשבח", "המגיע", "לכתפים"]
def paragraph3 : List String := ["לא", "קשיא", "הא", "דמסיק", "ביה", "כשיעור", "ארעא", "ושבחא", "הא", "דלא", "מסיק", "ביה", "אלא", "כשיעור", "ארעא", "דיהיב", "ליה", "שבחיה", "ומסליק", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev compensate (land gain debt : Nat) := land + gain - debt

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase (l g : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 3 = ["וקא", "מגבי", "שמואל"] ∧
     (words.drop 13).take 6 = ["הא", "דמסיק", "ביה", "כשיעור", "ארעא", "ושבחא"]) ∧
    (compensate l g (l + g) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold compensate; omega

theorem consequence (l g : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 12 = ["הא", "דלא", "מסיק", "ביה", "אלא", "כשיעור", "ארעא", "דיהיב", "ליה", "שבחיה", "ומסליק", "ליה"]) ∧
    (compensate l g l = g) := by
  refine ⟨by decide, ?_⟩
  unfold compensate; omega

end Talmud.ShmuelAndTheValueOfImprovement
