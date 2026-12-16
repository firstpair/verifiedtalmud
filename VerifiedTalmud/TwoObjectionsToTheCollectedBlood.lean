import VerifiedTalmud.Catalog
/-! 35a:1–2. Track only the two objections in these paragraphs. Counting exudate as blood answers the mixture objection while prior collection in a vessel remains a premise. The appeal to priestly diligence supports the collection premise. Only a collected sample with admixture distinguishes the classifications. -/
namespace Talmud.TwoObjectionsToTheCollectedBlood
open Catalog

def paragraph1 : List String := ["אף", "אני", "לא", "אמרתי", "אלא", "כשנתקבל", "בכלי", "והוא", "גופיה", "מנא", "ידע", "כהנים", "זריזין", "ועבדין", "הייא", "ומשתפכין"]
def paragraph2 : List String := ["והלא", "דם", "התמצית", "מעורב", "בו", "רבי", "יהודה", "לטעמיה", "דאמר", "דם", "התמצית", "קרי", "דם"]

def words : List String := paragraph1 ++ paragraph2
abbrev passes108 (collected mixed counts : Bool) := collected && (!mixed || counts)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 3 = ["אלא", "כשנתקבל", "בכלי"] ∧
     (words.drop 16).take 5 = ["והלא", "דם", "התמצית", "מעורב", "בו"] ∧
     (words.drop 21).take 8 = ["רבי", "יהודה", "לטעמיה", "דאמר", "דם", "התמצית", "קרי", "דם"]) ∧
    (passes108 c m true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 2 = ["כהנים", "זריזין"] ∧
     (words.drop 16).take 5 = ["והלא", "דם", "התמצית", "מעורב", "בו"] ∧
     (words.drop 25).take 4 = ["דם", "התמצית", "קרי", "דם"]) ∧
    (passes108 c m true ≠ passes108 c m false ↔ c = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.TwoObjectionsToTheCollectedBlood
