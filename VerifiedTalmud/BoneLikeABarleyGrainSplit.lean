import VerifiedTalmud.Catalog
/-! 52b:2–4. The flags mark Rabbi Akiva’s view and that the bone was split. ר"ע is Rabbi Akiva. He deems it impure; Rabbi Yoḥanan ben Nuri deems it pure. The flags are as before. The count includes only rulings where many disagree with him; here a single Sage disagrees. An unsplit bone is impure on both views. -/
namespace Talmud.BoneLikeABarleyGrainSplit
open Catalog

def paragraph2 : List String := ["כל", "היכא", "דפליגי", "עליה", "רבים", "לאפוקי", "עצם", "כשעורה", "דיחיד", "הוא", "דפליג", "עליה", "דתני'", "עצם", "כשעורה", "שנחלק", "לשנים", "ר\"ע", "מטמא", "ורבי", "יוחנן", "בן", "נורי", "מטהר"]
def paragraph3 : List String := ["ואי", "בעית", "אימא", "כי", "קתני", "אבר", "מן", "המת", "אבר", "מן", "החי", "לא", "קתני"]
def paragraph4 : List String := ["ואיבעית", "אימא", "כי", "קתני", "כל", "היכא", "דנזיר", "מגלח", "על", "אהילו", "לאפוקי", "עצם", "כשעורה", "דלא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev impure (akivaView barleyBoneSplit : Bool) : Bool := akivaView || !barleyBoneSplit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 17).take 2 = ["ר\"ע", "מטמא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 19).take 5 = ["ורבי", "יוחנן", "בן", "נורי", "מטהר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 13).take 6 = ["עצם", "כשעורה", "שנחלק", "לשנים", "ר\"ע", "מטמא"]) ∧
    (impure true s = true ∧ impure false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 8).take 4 = ["דיחיד", "הוא", "דפליג", "עליה"]) ∧
    (impure a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BoneLikeABarleyGrainSplit
