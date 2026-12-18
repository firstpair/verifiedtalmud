import VerifiedTalmud.Catalog
/-! 14a:2. Rav and Shmuel, like Rabbi Yohanan at 14a:1, dispute whether Beit Shammai acted on their view. Before the Divine Voice acting is evident, after it refraining is evident. Exactly one of the two views lacks an evident reason, so the Gemara must explain it. -/
namespace Talmud.BeforeOrAfterTheDivineVoice
open Catalog

def words : List String := ["אימת", "אילימא", "קודם", "בת", "קול", "מ\"ט", "דמ\"ד", "לא", "עשו", "ואלא", "לאחר", "בת", "קול", "מ\"ט", "דמ\"ד", "עשו"]

def context14ap1 : List String := ["מי", "סברת", "עשו", "ב\"ש", "כדבריהם", "לא", "עשו", "ב\"ש", "כדבריהם", "ור'", "יוחנן", "אמר", "עשו", "ועשו", "ובפלוגתא", "[דרב", "ושמואל]", "דרב", "אומר", "לא", "עשו", "ב\"ש", "כדבריהם", "ושמואל", "אמר", "עשו", "ועשו"]
abbrev didNot2175 (beforeVoice : Bool) := !beforeVoice
abbrev did2175 (beforeVoice : Bool) := beforeVoice
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context14ap1.drop 9).take 2 = ["ור'", "יוחנן"]) else
  if p = «rav» then decide ((context14ap1.drop 17).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((context14ap1.drop 23).take 1 = ["ושמואל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 16 = ["אימת", "אילימא", "קודם", "בת", "קול", "מ\"ט", "דמ\"ד", "לא", "עשו", "ואלא", "לאחר", "בת", "קול", "מ\"ט", "דמ\"ד", "עשו"]) ∧
    ((didNot2175 b && did2175 b) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 7 = ["ואלא", "לאחר", "בת", "קול", "מ\"ט", "דמ\"ד", "עשו"]) ∧
    ((didNot2175 b != did2175 b) = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BeforeOrAfterTheDivineVoice
