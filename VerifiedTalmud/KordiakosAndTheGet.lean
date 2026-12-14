import VerifiedTalmud.Catalog
/-! 67b:9–11. The first flag marks an instruction given while sane, the second a retraction made while ill. Only the instruction counts; Shmuel explains kordiakos as the effect of new wine. He is asked yes and no questions three times. -/
namespace Talmud.KordiakosAndTheGet
open Catalog

def paragraph9 : List String := ["מתני׳", "מי", "שאחזו", "קורדייקוס", "ואמר", "כתבו", "גט", "לאשתי", "לא", "אמר", "כלום", "אמר", "כתבו", "גט", "לאשתי", "ואחזו", "קורדייקוס", "וחזר", "ואמר", "לא", "תכתבנו", "אין", "דבריו", "האחרונים", "כלום"]
def paragraph10 : List String := ["נשתתק", "ואמרו", "לו", "נכתוב", "גט", "לאשתך", "והרכין", "בראשו", "בודקין", "אותו", "שלשה", "פעמים", "אם", "אמר", "על", "לאו", "לאו", "ועל", "הן", "הן", "הרי", "אלו", "יכתבו", "ויתנו:"]
def paragraph11 : List String := ["גמ׳", "מאי", "קורדייקוס", "אמר", "שמואל", "דנכתיה", "חמרא", "חדתא", "דמעצרתא", "וליתני", "מי", "שנשכו", "יין", "חדש", "הא", "קמ\"ל", "דהא", "רוחא", "קורדייקוס", "שמה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev writeGet (saneAtInstruction retractedWhenIll : Bool) := saneAtInstruction
abbrev checks : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 52).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 10 = ["ואחזו", "קורדייקוס", "וחזר", "ואמר", "לא", "תכתבנו", "אין", "דבריו", "האחרונים", "כלום"]) ∧
    (writeGet true r = true ∧ writeGet false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 4 = ["בודקין", "אותו", "שלשה", "פעמים"]) ∧
    (n = checks → n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold checks
  omega

end Talmud.KordiakosAndTheGet
