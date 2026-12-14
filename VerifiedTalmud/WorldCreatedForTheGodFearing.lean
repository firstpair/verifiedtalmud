import VerifiedTalmud.Catalog
/-! 6b:34–36. The first flag marks any person and the second marks the fear of Heaven. Rav Huna attaches the heeding of one’s words to the fear of Heaven alone. The saying is given to Ben Azzai with one alternative attribution, to Ben Zoma. One view therefore carries two names; the passage does not decide between them, and both people are linked as named in it. -/
namespace Talmud.WorldCreatedForTheGodFearing
open Catalog

def paragraph34 : List String := ["וא\"ר", "חלבו", "אמר", "רב", "הונא", "כל", "אדם", "שיש", "בו", "יראת", "שמים", "דבריו", "נשמעין", "שנאמר", "(קהלת", "יב,", "יג)", "סוף", "דבר", "הכל", "נשמע", "את", "האלהים", "ירא", "וגו'"]
def paragraph35 : List String := ["מאי", "(קהלת", "יב,", "יג)", "כי", "זה", "כל", "האדם", "א\"ר", "אלעזר", "אמר", "הקב\"ה", "כל", "העולם", "כלו", "לא", "נברא", "אלא", "בשביל", "זה"]
def paragraph36 : List String := ["רבי", "אבא", "בר", "כהנא", "אמר", "שקול", "זה", "כנגד", "כל", "העולם", "כולו", "ר'", "שמעון", "בן", "עזאי", "אומר", "ואמרי", "לה", "ר'", "שמעון", "בן", "זומא", "אומר", "כל", "העולם", "כולו", "לא", "נברא", "אלא", "לצוות", "לזה:"]

def words : List String := paragraph34 ++ paragraph35 ++ paragraph36
abbrev heeded (isPerson fearsHeaven : Bool) := isPerson && fearsHeaven
abbrev attributions (alternates : Nat) : Nat := 1 + alternates

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 1).take 3 = ["חלבו", "אמר", "רב"]) else
  if p = «rav-huna» then decide ((words.drop 2).take 4 = ["אמר", "רב", "הונא", "כל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 34).take 3 = ["אלעזר", "אמר", "הקב\"ה"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 45).take 4 = ["רבי", "אבא", "בר", "כהנא"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 57).take 3 = ["שמעון", "בן", "עזאי"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 64).take 3 = ["שמעון", "בן", "זומא"]) else
  false

theorem textualCase (p f : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (words.drop 5).take 8 = ["כל", "אדם", "שיש", "בו", "יראת", "שמים", "דבריו", "נשמעין"]) ∧
    (heeded true f = f ∧ (heeded p f = true ↔ (p = true ∧ f = true))) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence (a : Nat) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     (words.drop 61).take 6 = ["ואמרי", "לה", "ר'", "שמעון", "בן", "זומא"]) ∧
    (a = 1 → attributions a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold attributions
  omega

end Talmud.WorldCreatedForTheGodFearing
