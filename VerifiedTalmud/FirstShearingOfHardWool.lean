import VerifiedTalmud.Catalog
/-! 137a:8–11. The first flag marks sheep and the second hard wool. The school of Rabbi Yishmael exempts sheep with hard wool, learned from warmed with the fleece of my sheep. The first flag marks ewes washed instead of shorn and the second the view of Rabbi Yose. The Rabbis exempt and Rabbi Yose holds liable, since for him the usual way counts. -/
namespace Talmud.FirstShearingOfHardWool
open Catalog

def paragraph8 : List String := ["מאן", "שמעת", "ליה", "האי", "סברא", "ר'", "יוסי", "הא", "מודי", "ר'", "יוסי", "במידי", "דאורחיה"]
def paragraph9 : List String := ["אלא", "כדאמר", "ר'", "יהושע", "בן", "לוי", "(דברים", "יח,", "ה)", "לעמוד", "לשרת", "דבר", "הראוי", "לשירות", "הכא", "נמי", "דבר", "הראוי", "לשירות"]
def paragraph10 : List String := ["אלא", "גיזה", "גיזה", "למאי", "אתא", "לכדתנא", "דבי", "ר'", "ישמעאל", "דתנא", "דבי", "ר'", "ישמעאל", "כבשים", "שצמרן", "קשה", "פטורים", "מראשית", "הגז", "שנאמר", "ומגז", "כבשי", "יתחמם"]
def paragraph11 : List String := ["תני", "חדא", "גוזז", "את", "העזים", "ושוטף", "את", "הרחלים", "פטור", "ותניא", "אידך", "הגוזז", "את", "העזים", "פטור", "ושוטף", "את", "הרחלים", "חייב", "לא", "קשיא", "הא", "רבנן", "והא", "ר'", "יוסי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev owesFirstShearing (sheep hardWool : Bool) := sheep && !hardWool
abbrev liableWashing (washedEwes yoseView : Bool) := washedEwes && yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 3 = ["יוסי", "במידי", "דאורחיה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 16).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 44).take 3 = ["ישמעאל", "כבשים", "שצמרן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 45).take 6 = ["כבשים", "שצמרן", "קשה", "פטורים", "מראשית", "הגז"]) ∧
    (owesFirstShearing true h = !h ∧ owesFirstShearing false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 74).take 4 = ["לא", "קשיא", "הא", "רבנן"]) ∧
    (liableWashing true y = y ∧ liableWashing false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.FirstShearingOfHardWool
