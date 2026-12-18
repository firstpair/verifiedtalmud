import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 122a:8–10. The first flag marks a human likeness, the second a shadow of a shadow, which demons lack, as Yonatan Shida told Rabbi Ḥanina. The first flag marks a time of danger; the second marks that the speaker was recognized. In danger it is written even without recognition, as the school of Rabbi Yishmael taught. -/
namespace Talmud.ShadowOfAShadowAndTheDisembodiedVoice
open Catalog

def paragraph8 : List String := ["והלכו", "ולא", "מצאו:", "ודלמא", "שד", "הוה", "א\"ר", "יהודה", "אמר", "רב", "שראו", "לו", "דמות", "אדם", "אינהו", "נמי", "דמו", "דחזו", "ליה", "בבואה"]
def paragraph9 : List String := ["ואינהו", "נמי", "אית", "להו", "בבואה", "דחזו", "ליה", "בבואה", "דבבואה", "ודלמא", "לדידהו", "אית", "להו", "בבואה", "דבבואה", "אמר", "רבי", "חנינא", "אמר", "לי", "יונתן", "שידא", "בבואה", "אית", "להו", "בבואה", "דבבואה", "לית", "להו"]
def paragraph10 : List String := ["ודלמא", "צרה", "הואי", "תנא", "דבי", "רבי", "ישמעאל", "בשעת", "הסכנה", "כותבין", "ונותנין", "אף", "על", "פי", "שאין", "מכירין:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev notADemon (humanLikeness shadowOfShadow : Bool) := humanLikeness && shadowOfShadow
abbrev writeInDanger (danger recognized : Bool) := danger || recognized

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 3 = ["אמר", "רב", "שראו"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 35).take 4 = ["אמר", "רבי", "חנינא", "אמר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 53).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((paragraph8.drop 6).take 2 = ["א\"ר", "יהודה"]) else
  if p = «yonatan-the-demon» then decide ((paragraph9.drop 20).take 2 = ["יונתן", "שידא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «yonatan-the-demon» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 41).take 8 = ["שידא", "בבואה", "אית", "להו", "בבואה", "דבבואה", "לית", "להו"]) ∧
    (notADemon true s = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «yonatan-the-demon» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 56).take 8 = ["בשעת", "הסכנה", "כותבין", "ונותנין", "אף", "על", "פי", "שאין"]) ∧
    (writeInDanger d false = d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShadowOfAShadowAndTheDisembodiedVoice
