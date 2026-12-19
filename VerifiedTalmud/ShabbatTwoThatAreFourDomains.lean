import VerifiedTalmud.Catalog
/-! 2b:1–7. Four. Four. -/
namespace Talmud.ShabbatTwoThatAreFourDomains
open Catalog

def paragraph1 : List String := ["ידיעות", "הטומאה", "שתים", "שהן", "ארבע"]
def paragraph2 : List String := ["מראות", "נגעים", "שנים", "שהן", "ד'"]
def paragraph3 : List String := ["יציאות", "השבת", "שתים", "שהן", "ארבע"]
def paragraph4 : List String := ["מאי", "שנא", "הכא", "דתני", "ב'", "שהן", "ד'", "בפנים", "וב'", "שהן", "ארבע", "בחוץ", "ומאי", "שנא", "התם", "דתני", "שתים", "שהן", "ארבע", "ותו", "לא"]
def paragraph5 : List String := ["הכא", "דעיקר", "שבת", "הוא", "תני", "אבות", "ותני", "תולדות", "התם", "דלאו", "עיקר", "שבת", "הוא", "אבות", "תני", "תולדות", "לא", "תני"]
def paragraph6 : List String := ["אבות", "מאי", "ניהו", "יציאות", "ויציאות", "תרי", "הויין"]
def paragraph7 : List String := ["וכי", "תימא", "מהן", "לחיוב", "ומהן", "לפטור", "והא", "דומיא", "דמראות", "נגעים", "קתני", "מה", "התם", "כולהו", "לחיובא", "אף", "הכא", "נמי", "כולהו", "לחיובא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev four5479 : Nat := 4

theorem textualCase  :
    ((words.drop 0).take 5 = ["ידיעות", "הטומאה", "שתים", "שהן", "ארבע"]) ∧
    (four5479 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["מראות", "נגעים", "שנים", "שהן", "ד'"]) ∧
    (four5479 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShabbatTwoThatAreFourDomains
