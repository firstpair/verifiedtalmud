import VerifiedTalmud.Catalog
/-! 82a:12–13. Act 0 is a bill of divorce, act 1 ḥalitza. Once the levir has married her, a bill of divorce releases her. One might have thought that the original levirate bond remains so that only ḥalitza releases her; the mishna teaches that after marriage a bill of divorce suffices. -/
namespace Talmud.LevirsWifeDivorcedByABill
open Catalog

def paragraph12 : List String := ["כנסה", "הרי", "היא", "כאשתו:", "למאי", "הלכתא", "אמר", "רבי", "יוסי", "בר'", "חנינא", "לומר", "שמגרשה", "בגט", "ומחזירה", "מגרשה", "בגט", "פשיטא"]
def paragraph13 : List String := ["מהו", "דתימא", "(דברים", "כה,", "ה)", "ויבמה", "אמר", "רחמנא", "ועדיין", "יבומין", "הראשונים", "עליה", "לא", "תיסגי", "לה", "בגט", "אלא", "בחליצה", "קא", "משמע", "לן"]

def words : List String := paragraph12 ++ paragraph13
abbrev releasedBy (married : Bool) (act : Nat) : Bool := if married then act == 0 else act == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 8).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 11).take 4 = ["לומר", "שמגרשה", "בגט", "ומחזירה"]) ∧
    (releasedBy true 0 = true ∧ releasedBy false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 30).take 9 = ["לא", "תיסגי", "לה", "בגט", "אלא", "בחליצה", "קא", "משמע", "לן"]) ∧
    (releasedBy true 1 = false ∧ releasedBy false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirsWifeDivorcedByABill
