import VerifiedTalmud.Catalog
/-! 81b:10–11. The question: his vow carries its own opening, so why is he compelled? The first flag marks Beit Shammai’s view, the second a vow naming figs. Ḥizkiya: the baraita is Beit Shammai, who follow the first expression: one who says “I am a nazirite from dried figs” is a nazirite by Beit Shammai, not by Beit Hillel. Plain Ḥizkiya is taken to be Ḥizkiya son of Rabbi Ḥiyya. -/
namespace Talmud.HizkiyaOnTheFirstExpression
open Catalog

def paragraph10 : List String := ["אמאי", "נדר", "ופתחו", "עמו", "הוא"]
def paragraph11 : List String := ["אמר", "חזקיה", "הא", "מני", "בית", "שמאי", "היא", "דאמרי", "תפוס", "לשון", "הראשון", "דתנן", "הריני", "נזיר", "מן", "הגרוגרות", "ומן", "הדבלה", "בית", "שמאי", "אומרים", "נזיר", "ובית", "הלל", "אומרים", "אינו", "נזיר"]

def words : List String := paragraph10 ++ paragraph11
abbrev isNazir (shammai figs : Bool) : Bool := shammai || !figs

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 6).take 1 = ["חזקיה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 5 = ["אמאי", "נדר", "ופתחו", "עמו", "הוא"]) ∧
    (isNazir s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 23).take 9 = ["בית", "שמאי", "אומרים", "נזיר", "ובית", "הלל", "אומרים", "אינו", "נזיר"]) ∧
    (isNazir true true = true ∧ isNazir false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HizkiyaOnTheFirstExpression
