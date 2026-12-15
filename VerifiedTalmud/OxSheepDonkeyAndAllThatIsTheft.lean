import VerifiedTalmud.Catalog
/-! 64a:12–15. The flags mark that the sheep and the donkey are stated explicitly. Without them the general term “theft” would be limited to what is offered on the altar or what is sanctified as firstborn; since both are stated, it includes everything. The list holds the general term and the four details: theft, ox, sheep, donkey and alive, five in all. The English attributes the explanation to Rava, who is not named in these Hebrew paragraphs. -/
namespace Talmud.OxSheepDonkeyAndAllThatIsTheft
open Catalog

def paragraph12 : List String := ["אילו", "כן", "הייתי", "אומר", "מה", "הפרט", "מפורש", "דבר", "הקרב", "לגבי", "מזבח", "אף", "כל", "הקרב", "לגבי", "מזבח", "מה", "יש", "להביא", "שה", "כשהוא", "אומר", "שה", "הרי", "שה", "אמור", "הא", "מה", "אני", "מקיים", "גניבה", "לרבות", "כל", "דבר"]
def paragraph13 : List String := ["יאמר", "גניבה", "ושור", "ושה", "וחיים", "והכל", "בכלל", "אילו", "כן", "הייתי", "אומר", "מה", "הפרט", "מפורש", "דבר", "הקדוש", "בבכורה", "אף", "כל", "דבר", "הקדוש", "בבכורה"]
def paragraph14 : List String := ["מה", "יש", "לך", "להביא", "חמור", "[כשהוא", "אומר", "חמור]", "הרי", "חמור", "אמור", "הא", "מה", "אני", "מקיים", "גניבה", "לרבות", "כל", "דבר"]
def paragraph15 : List String := ["יאמר", "גניבה", "ושור", "ושה", "וחמור", "וחיים", "והכל", "בכלל", "אילו", "כן", "הייתי", "אומר", "מה", "הפרט", "מפורש", "בעלי", "חיים", "אף", "כל", "ב\"ח"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev generalCoversAll (sheepStated donkeyStated : Bool) : Bool := sheepStated && donkeyStated
abbrev termsInVerse : List String := ["theft", "ox", "sheep", "donkey", "alive"]

theorem textualCase (s d : Bool) :
    ((words.drop 20).take 6 = ["כשהוא", "אומר", "שה", "הרי", "שה", "אמור"]) ∧
    (generalCoversAll s d = true ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (n : Nat) :
    ((words.drop 75).take 8 = ["יאמר", "גניבה", "ושור", "ושה", "וחמור", "וחיים", "והכל", "בכלל"]) ∧
    (n + termsInVerse.length = n + 5) := by
  refine ⟨by decide, ?_⟩
  simp [termsInVerse]

end Talmud.OxSheepDonkeyAndAllThatIsTheft
