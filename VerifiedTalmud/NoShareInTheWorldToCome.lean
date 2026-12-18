import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 90a:15–16. First flag: he is of Israel; second: he denies resurrection from the Torah, or Torah from Heaven, or is a heretic. All Israel has a share except such deniers. Flags: he reads external books; he whispers a verse over a wound (both Rabbi Akiva, ר״ע); he pronounces the Name as written (Abba Shaul). Any one excludes him. -/
namespace Talmud.NoShareInTheWorldToCome
open Catalog

def paragraph15 : List String := ["מתני׳", "כל", "ישראל", "יש", "להם", "חלק", "לעולם", "הבא", "שנאמר", "(ישעיהו", "ס,", "כא)", "ועמך", "כולם", "צדיקים", "לעולם", "יירשו", "ארץ", "נצר", "מטעי", "מעשה", "ידי", "להתפאר", "ואלו", "שאין", "להם", "חלק", "לעולם", "הבא", "האומר", "אין", "תחיית", "המתים", "מן", "התורה", "ואין", "תורה", "מן", "השמים", "ואפיקורוס"]
def paragraph16 : List String := ["ר\"ע", "אומר", "אף", "הקורא", "בספרים", "החיצונים", "והלוחש", "על", "המכה", "ואומר", "(שמות", "טו,", "כו)", "כל", "המחלה", "אשר", "שמתי", "במצרים", "לא", "אשים", "עליך", "כי", "אני", "ה'", "רופאך", "אבא", "שאול", "אומר", "אף", "ההוגה", "את", "השם", "באותיותיו"]

def words : List String := paragraph15 ++ paragraph16
abbrev share (israelite denier : Bool) : Bool := israelite && !denier
abbrev excluded (externalBooks whispersVerse pronouncesName : Bool) : Bool := externalBooks || whispersVerse || pronouncesName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 40).take 1 = ["ר\"ע"]) else
  if p = «abba-shaul» then decide ((words.drop 65).take 2 = ["אבא", "שאול"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph15.drop 9).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (i : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 1).take 7 = ["כל", "ישראל", "יש", "להם", "חלק", "לעולם", "הבא"]) ∧
    (share true false = true ∧ share i true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (e w p : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 42).take 4 = ["אף", "הקורא", "בספרים", "החיצונים"]) ∧
    (excluded true w p = true ∧ excluded e true p = true ∧ excluded e w true = true ∧ excluded false false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> cases p <;> decide

end Talmud.NoShareInTheWorldToCome
