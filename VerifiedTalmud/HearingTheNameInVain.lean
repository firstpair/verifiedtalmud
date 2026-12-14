import VerifiedTalmud.Catalog
/-! 7b:4–5. The first flag marks hearing the name of God mentioned in vain and the second that the listener ostracized the speaker. Rav Ḥanin is read as the catalog’s Rav Ḥanin entry. The baraita names death or poverty, and the Gemara has just equated poverty with death. -/
namespace Talmud.HearingTheNameInVain
open Catalog

def paragraph4 : List String := ["אמר", "רב", "חנין", "אמר", "רב", "השומע", "הזכרת", "השם", "מפי", "חבירו", "צריך", "לנדותו", "ואם", "לא", "נידהו", "הוא", "עצמו", "יהא", "בנידוי", "שכל", "מקום", "שהזכרת", "השם", "מצויה", "שם", "עניות", "מצויה"]
def paragraph5 : List String := ["ועניות", "כמיתה", "שנאמר", "(שמות", "ד", "יט)", "כי", "מתו", "כל", "האנשים", "ותניא", "כל", "מקום", "שנתנו", "חכמים", "עיניהם", "או", "מיתה", "או", "עוני"]

def words : List String := paragraph4 ++ paragraph5
abbrev listenerOstracized (heard ostracizedOther : Bool) := heard && !ostracizedOther
abbrev befalls (death poverty : Bool) := death || poverty

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 1).take 2 = ["רב", "חנין"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (h o : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 14 = ["השומע", "הזכרת", "השם", "מפי", "חבירו", "צריך", "לנדותו", "ואם", "לא", "נידהו", "הוא", "עצמו", "יהא", "בנידוי"]) ∧
    (listenerOstracized h o = true ↔ h = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (d p : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 9 = ["כל", "מקום", "שנתנו", "חכמים", "עיניהם", "או", "מיתה", "או", "עוני"]) ∧
    (befalls d p = false ↔ d = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.HearingTheNameInVain
