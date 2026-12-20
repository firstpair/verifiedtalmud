import VerifiedTalmud.Catalog
/-! 39b:10. After Rava’s challenge, test retroactive identification of a prior share. Even like-for-like division, sufficient in Rav Anan’s account, fails under Rav Naḥman’s stated premise. A common ownerless starting point avoids needing that premise. Use the named dispute on 39a and the closing explanation on 39b. Rav Naḥman follows the intended recipient, Rav Sheshet the drawer. The English introduction also mentions Rava, who raises the intervening objection. Compare membership of an arbitrary destination in each limit. -/
namespace Talmud.WaterDrawnForAnother
open Catalog

def words : List String := ["אלא", "דכולי", "עלמא", "בירא", "דהפקרא", "היא", "אלא", "הכא", "במגביה", "מציאה", "לחבירו", "קא", "מיפלגי", "מר", "סבר", "קנה", "ומר", "סבר", "לא", "קנה:"]
def context39bp9 : List String := ["ורב", "נחמן", "אמר", "אפילו", "חלקו", "גדים", "כנגד", "גדים", "וטלאים", "כנגד", "טלאים", "אין", "אומר", "זה", "חלקו", "המגיעו", "משעה", "ראשונה", "לכך"]
def context39bp7 : List String := ["ואמר", "רב", "ענן", "לא", "שנו", "אלא", "שחלקו", "גדים", "כנגד", "טלאים", "וטלאים", "כנגד", "גדים"]
def context39ap14 : List String := ["ושל", "עולי", "בבל", "כרגלי", "הממלא:", "אתמר", "מילא", "ונתן", "לחבירו", "רב", "נחמן", "אמר", "כרגלי", "מי", "שנתמלאו", "לו", "רב", "ששת", "אמר", "כרגלי", "הממלא"]
def context39ap16 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "הריני", "עליך", "חרם", "המודר", "אסור"]
def context39ap15 : List String := ["במאי", "קא", "מיפלגי", "מר", "סבר", "בירא", "דהפקרא", "הוא", "ומר", "סבר", "בירא", "דשותפי", "הוא"]


def originalShare (sameKind allowsRetro : Bool) := sameKind && allowsRetro
def inLimit (acquires drawer recipient : Bool) := if acquires then recipient else drawer

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context39bp9.drop 0).take 3 = ["ורב", "נחמן", "אמר"]) else
  if p = «rav-anan» then decide ((context39bp7.drop 0).take 3 = ["ואמר", "רב", "ענן"]) else
  if p = «rav-sheshet» then decide ((context39ap14.drop 16).take 3 = ["רב", "ששת", "אמר"]) else
  if p = «rava» then decide ((context39ap16.drop 0).take 2 = ["איתיביה", "רבא"]) else
  false

theorem partnership (same : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (context39ap15.drop 10).take 3 = ["בירא", "דשותפי", "הוא"] ∧
     (words.drop 0).take 6 = ["אלא", "דכולי", "עלמא", "בירא", "דהפקרא", "היא"]) ∧
    (originalShare same true ≠ originalShare same false ↔ same = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem acquisition (drawer recipient : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (context39ap14.drop 9).take 7 = ["רב", "נחמן", "אמר", "כרגלי", "מי", "שנתמלאו", "לו"] ∧
     (words.drop 8).take 5 = ["במגביה", "מציאה", "לחבירו", "קא", "מיפלגי"] ∧
     (words.drop 13).take 7 = ["מר", "סבר", "קנה", "ומר", "סבר", "לא", "קנה:"]) ∧
    (inLimit true drawer recipient ≠ inLimit false drawer recipient ↔ drawer ≠ recipient) := by
  refine ⟨by decide, ?_⟩
  cases drawer <;> cases recipient <;> decide

end Talmud.WaterDrawnForAnother
