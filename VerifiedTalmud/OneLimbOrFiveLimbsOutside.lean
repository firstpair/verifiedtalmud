import VerifiedTalmud.Catalog
/-! 108b:8–10. The flags mark slaughter outside the courtyard and that it is for Heaven. From “he has shed blood” he holds the slaughterer liable outside even when it is for a person. Reish Lakish (ר"ל) places the dispute at four or five limbs: Rabbi Shimon counts one per limb, Rabbi Yosei one in all. For a single limb all agree on one. -/
namespace Talmud.OneLimbOrFiveLimbsOutside
open Catalog

def paragraph8 : List String := ["ורבי", "יוסי", "מדהאי", "איש", "איש", "דברה", "תורה", "כלשון", "בני", "אדם", "ההוא", "איש", "איש", "נמי", "דברה", "תורה", "כלשון", "בני", "אדם", "ואלא", "השוחט", "להדיוט", "מנא", "ליה", "דחייב", "נפקא", "ליה", "(ויקרא", "יז,", "ד)", "מדם", "יחשב", "לאיש", "ההוא", "דם", "שפך", "ואפילו", "השוחט", "לאיש:"]
def paragraph9 : List String := ["העלה", "וחזר", "והעלה", "כו':"]
def paragraph10 : List String := ["אמר", "ר\"ל", "מחלוקת", "בד'", "וה'", "אברים", "דמר", "סבר", "כי", "כתיב", "לעשות", "אותו", "על", "השלם", "הוא", "חייב", "ואינו", "חייב", "על", "החסר", "אכל", "בהמה", "כתיב", "ומר", "סבר", "אכל", "אבר", "ואבר", "כתיב", "אבל", "אבר", "אחד", "דברי", "הכל", "אינו", "חייב", "אלא", "אחת"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liableOutside (outside forHeaven : Bool) : Bool := outside || (outside && forHeaven)
abbrev shimonCount (limbs : Nat) : Nat := limbs
abbrev yoseiCount (limbs : Nat) : Nat := min limbs 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["ורבי", "יוסי", "מדהאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 43).take 3 = ["אמר", "ר\"ל", "מחלוקת"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 34).take 4 = ["דם", "שפך", "ואפילו", "השוחט"]) ∧
    (liableOutside true h = true ∧ liableOutside false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 72).take 6 = ["אבל", "אבר", "אחד", "דברי", "הכל", "אינו"]) ∧
    (shimonCount 1 = yoseiCount 1 ∧ (n ≥ 4 → shimonCount n ≠ yoseiCount n)) := by
  refine ⟨by decide, ?_⟩
  unfold shimonCount yoseiCount
  omega

end Talmud.OneLimbOrFiveLimbsOutside
