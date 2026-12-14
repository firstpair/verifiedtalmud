import VerifiedTalmud.Catalog
/-! 71b:7–8. The first flag marks slaughter for its own purpose, the second Shabbat. Slaughtered for another purpose on Shabbat, it is disqualified and he brings a sin offering. The first flag marks offerings fit for a Paschal lamb, the second Rabbi Eliezer’s view. Unfit ones make him liable on all views; for fit ones Rabbi Eliezer obligates and Rabbi Yehoshua exempts. These are the Tannaim Rabbi Eliezer ben Hyrcanus and Rabbi Yehoshua ben Ḥananya. -/
namespace Talmud.OtherOfferingsSlaughteredAsPaschal
open Catalog

def paragraph7 : List String := ["מתני׳", "הפסח", "ששחטו", "שלא", "לשמו", "בשבת", "חייב", "עליו", "חטאת"]
def paragraph8 : List String := ["ושאר", "כל", "הזבחים", "ששחטן", "לשם", "פסח", "אם", "אינן", "ראויין", "חייב", "ואם", "ראויין", "הן", "רבי", "אליעזר", "מחייב", "חטאת", "ור'", "יהושע", "פוטר"]

def words : List String := paragraph7 ++ paragraph8
abbrev pesachLiable (forItsName onShabbat : Bool) := onShabbat && !forItsName
abbrev sinOffering (fitForPesach eliezerView : Bool) := !fitForPesach || eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 3 = ["רבי", "אליעזר", "מחייב"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 26).take 3 = ["ור'", "יהושע", "פוטר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 8 = ["הפסח", "ששחטו", "שלא", "לשמו", "בשבת", "חייב", "עליו", "חטאת"]) ∧
    (pesachLiable false s = s ∧ pesachLiable true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 7 = ["ואם", "ראויין", "הן", "רבי", "אליעזר", "מחייב", "חטאת"]) ∧
    (sinOffering false false = true ∧ sinOffering true true = true ∧ sinOffering true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OtherOfferingsSlaughteredAsPaschal
