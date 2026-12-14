import VerifiedTalmud.Catalog
/-! 21b:21–22. The flags mark a bathhouse and a privy. The scroll may go wherever neither applies. The flags mark Ashurit script and the holy tongue. The statement is attributed to Mar Zutra or Mar Ukva, and the change is placed in the days of Ezra. -/
namespace Talmud.ScrollPlacesAndScripts
open Catalog

def paragraph21 : List String := ["אותה", "שיוצאה", "ונכנסת", "עמו", "(עושה", "אותה", "כמין", "קמיע", "ותולה", "בזרועו", "שנאמר", "(תהלים", "טז,", "ח)", "שויתי", "ה'", "לנגדי", "תמיד", "כי", "מימיני", "בל", "אמוט)", "אינו", "נכנס", "בה", "לא", "לבית", "המרחץ", "ולא", "לבית", "הכסא", "שנאמר", "(דברים", "יז,", "יט)", "והיתה", "עמו", "וקרא", "בו", "מקום", "הראוי", "לקראות", "בו"]
def paragraph22 : List String := ["אמר", "מר", "זוטרא", "ואיתימא", "מר", "עוקבא", "בתחלה", "ניתנה", "תורה", "לישראל", "בכתב", "עברי", "ולשון", "הקודש", "חזרה", "וניתנה", "להם", "בימי", "עזרא", "בכתב", "אשורית", "ולשון", "ארמי", "ביררו", "להן", "לישראל", "כתב", "אשורית", "ולשון", "הקודש", "והניחו", "להדיוטות", "כתב", "עברית", "ולשון", "ארמי"]

def words : List String := paragraph21 ++ paragraph22
abbrev mayCarry (bath privy : Bool) := !(bath || privy)
abbrev chosen (ashurit holy : Bool) := ashurit && holy

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 44).take 2 = ["מר", "זוטרא"]) else
  if p = «mar-ukva» then decide ((words.drop 47).take 2 = ["מר", "עוקבא"]) else
  if p = «ezra» then decide ((words.drop 61).take 1 = ["עזרא"]) else
  false

theorem textualCase (b p : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 22).take 9 = ["אינו", "נכנס", "בה", "לא", "לבית", "המרחץ", "ולא", "לבית", "הכסא"]) ∧
    (mayCarry b p = true ↔ b = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem consequence (a h : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 66).take 7 = ["ביררו", "להן", "לישראל", "כתב", "אשורית", "ולשון", "הקודש"]) ∧
    (chosen a h = true ↔ a = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.ScrollPlacesAndScripts
