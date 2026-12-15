import VerifiedTalmud.Catalog
/-! 23b:9–10. The flags mark that a blemish disqualifies it and that the act is “corruption”. Corruption means licentiousness and idolatry, which disqualify wherever a blemish does. The flags mark Rabbi Eliezer’s view and a purchase from a gentile. “The children of Israel shall take” excludes gentiles. Rabbi Eliezer is the Tanna Rabbi Eliezer ben Hyrcanus; Sheila, who reports the reason, is left unnamed because the catalog has several Sheilas. -/
namespace Talmud.RedHeiferAndCorruption
open Catalog

def paragraph9 : List String := ["דבר", "ערוה", "דכתיב", "(בראשית", "ו,", "יב)", "כי", "השחית", "כל", "בשר", "את", "דרכו", "על", "הארץ", "וע\"ז", "דכתיב", "(דברים", "ד,", "טז)", "פן", "תשחיתון", "ועשיתם", "לכם", "פסל", "והא", "פרה", "נמי", "הואיל", "ומום", "פוסל", "בה", "דבר", "ערוה", "ועבודת", "כוכבים", "פסלי", "בה"]
def paragraph10 : List String := ["גופא", "תני", "שילא", "מ\"ט", "דרבי", "אליעזר", "דכתיב", "(במדבר", "יט,", "ב)", "דבר", "אל", "בני", "ישראל", "ויקחו", "בני", "ישראל", "יקחו", "ואין", "העובדי", "כוכבים", "יקחו", "אלא", "מעתה", "(שמות", "כה,", "ב)", "דבר", "אל", "בני", "ישראל", "ויקחו", "לי", "תרומה", "ה\"נ", "דבני", "ישראל", "יקחו", "ואין", "העובדי", "כוכבים", "יקחו"]

def words : List String := paragraph9 ++ paragraph10
abbrev disqualifies (blemishDisqualifies corruption : Bool) : Bool := blemishDisqualifies && corruption
abbrev mayBuyFromGentile (eliezerView fromGentile : Bool) : Bool := !(eliezerView && fromGentile)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 41).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 8 = ["כי", "השחית", "כל", "בשר", "את", "דרכו", "על", "הארץ"]) ∧
    (disqualifies b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (e g : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 51).take 8 = ["ויקחו", "בני", "ישראל", "יקחו", "ואין", "העובדי", "כוכבים", "יקחו"]) ∧
    (mayBuyFromGentile e g = true ↔ e = false ∨ g = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases g <;> decide

end Talmud.RedHeiferAndCorruption
