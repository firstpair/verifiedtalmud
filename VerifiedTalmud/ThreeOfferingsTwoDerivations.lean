import VerifiedTalmud.Catalog
/-! 37a:8–9. Track the warrant for altar blood and portions. If Numbers is read of the firstborn alone, the tithe and Paschal offering are exactly the two cases supplied by the general verse. Rabbi Yosei HaGelili reads the plural blood and fat in Numbers as already covering all three. This achieves the same coverage without spending the additional verse on this inference. -/
namespace Talmud.ThreeOfferingsTwoDerivations
open Catalog

def paragraph8 : List String := ["אכתי", "להכי", "הוא", "דאתא", "מיבעי", "ליה", "לכדתניא", "ר'", "ישמעאל", "אומר", "מתוך", "שנאמר", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "או", "בכור", "כשב", "או", "בכור", "עז", "וגו'", "למדנו", "לבכור", "שטעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח", "מעשר", "ופסח", "מנין", "תלמוד", "לומר", "ודם", "זבחיך", "ישפך"]
def paragraph9 : List String := ["סבר", "לה", "כר'", "יוסי", "הגלילי"]

def words : List String := paragraph8 ++ paragraph9
def context37ap8 : List String := ["אכתי", "להכי", "הוא", "דאתא", "מיבעי", "ליה", "לכדתניא", "ר'", "ישמעאל", "אומר", "מתוך", "שנאמר", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "או", "בכור", "כשב", "או", "בכור", "עז", "וגו'", "למדנו", "לבכור", "שטעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח", "מעשר", "ופסח", "מנין", "תלמוד", "לומר", "ודם", "זבחיך", "ישפך"]
def context37ap9 : List String := ["סבר", "לה", "כר'", "יוסי", "הגלילי"]
def context37ap10 : List String := ["דתניא", "רבי", "יוסי", "הגלילי", "אומר", "דמו", "לא", "נאמר", "אלא", "דמם", "חלבו", "לא", "נאמר", "אלא", "חלבם", "לימד", "על", "בכור", "מעשר", "ופסח", "שטעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]
inductive Animal where
  | firstborn | tithe | paschal
  deriving DecidableEq
def fromNumbers (plural : Bool) (a : Animal) :=
  plural || a == .firstborn
def supplied (plural additional : Bool) (a : Animal) := fromNumbers plural a || additional
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context37ap8.drop 7).take 2 = ["ר'", "ישמעאל"]) else
  if p = «rabbi-yose-hagelili» then decide ((context37ap9.drop 2).take 3 = ["כר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (a : Animal) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 25).take 11 = ["למדנו", "לבכור", "שטעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח", "מעשר", "ופסח", "מנין"] ∧
     (words.drop 38).take 3 = ["ודם", "זבחיך", "ישפך"]) ∧
    (supplied false true a = true ∧ (fromNumbers false a = false ↔ a ≠ .firstborn)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Animal) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 41).take 5 = ["סבר", "לה", "כר'", "יוסי", "הגלילי"]) ∧
    (((context37ap10.drop 5).take 10 = ["דמו", "לא", "נאמר", "אלא", "דמם", "חלבו", "לא", "נאמר", "אלא", "חלבם"]) ∧ (supplied true false a = supplied false true a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThreeOfferingsTwoDerivations
