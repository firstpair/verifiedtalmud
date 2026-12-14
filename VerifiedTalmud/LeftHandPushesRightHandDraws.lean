import VerifiedTalmud.Catalog
/-! 107b:8–9. The first flag marks the left hand pushing away, the second the right hand pushing away as well. Elisha pushed Gehazi with both hands, and Yehoshua ben Peraḥya pushed away his student (named in the bracketed censored text by an abbreviation, left unnamed here), so both fail the rule. Elisha’s rebuke lists eight things: silver, garments, olive groves, vineyards, sheep, cattle, slaves and maidservants. The Gemara says Gehazi took only silver and garments. -/
namespace Talmud.LeftHandPushesRightHandDraws
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "לעולם", "תהא", "שמאל", "דוחה", "וימין", "מקרבת", "לא", "כאלישע", "שדחפו", "לגחזי", "בשתי", "ידים", "[ולא", "כרבי", "יהושע", "בן", "פרחיה", "שדחפו", "ליש\"ו", "בשתי", "ידים]"]
def paragraph9 : List String := ["גחזי", "דכתיב", "(מלכים", "ב", "ה,", "כג)", "ויאמר", "נעמן", "הואל", "וקח", "ככרים", "(ויפצר)", "[ויפרץ]", "בו", "ויצר", "ככרים", "כסף", "וגו'", "ויאמר", "אליו", "אלישע", "מאין", "גחזי", "ויאמר", "לא", "הלך", "עבדך", "אנה", "ואנה", "ויאמר", "אליו", "לא", "לבי", "הלך", "כאשר", "הפך", "איש", "מעל", "מרכבתו", "לקראתך", "העת", "לקחת", "את", "הכסף", "ולקחת", "בגדים", "וזיתים", "וכרמים", "וצאן", "ובקר", "ועבדים", "ושפחות", "ומי", "שקל", "כולי", "האי", "כסף", "ובגדים", "הוא", "דשקל"]

def words : List String := paragraph8 ++ paragraph9
abbrev balanced (leftPushes rightPushes : Bool) : Bool := leftPushes && !rightPushes
abbrev untaken (listed taken : Nat) : Nat := listed - taken

def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 9).take 2 = ["כאלישע", "שדחפו"]) else
  if p = «gechazi» then decide ((words.drop 11).take 3 = ["לגחזי", "בשתי", "ידים"]) else
  if p = «yehoshua-b-perachya» then decide ((words.drop 16).take 3 = ["יהושע", "בן", "פרחיה"]) else
  if p = «naaman» then decide ((words.drop 29).take 2 = ["ויאמר", "נעמן"]) else
  false

theorem textualCase (l r : Bool) :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     inPassage «yehoshua-b-perachya» = true ∧
     inPassage «naaman» = true ∧
     (words.drop 2).take 6 = ["לעולם", "תהא", "שמאל", "דוחה", "וימין", "מקרבת"]) ∧
    (balanced l r = true ↔ (l = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem consequence  :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     inPassage «yehoshua-b-perachya» = true ∧
     inPassage «naaman» = true ∧
     (words.drop 75).take 8 = ["ומי", "שקל", "כולי", "האי", "כסף", "ובגדים", "הוא", "דשקל"]) ∧
    (untaken 8 2 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftHandPushesRightHandDraws
