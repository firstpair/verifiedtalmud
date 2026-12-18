import VerifiedTalmud.Catalog
/-! 70b:16. Rabbi Yonatan answers Ben Azzai concerning Rabbi Yishmael’s derivation at 70b:12–15. Test correspondence for carcass impurity. The two inclusions preserve the clean or unclean distinction. Switching the target category reverses membership. -/
namespace Talmud.WildAnimalsWithinTheCorrespondingClass
open Catalog

def words : List String := ["חיה", "טהורה", "בכלל", "בהמה", "טהורה", "חיה", "טמאה", "בכלל", "בהמה", "טמאה"]

def context70bp12 : List String := ["תניא", "אמר", "ר'", "יונתן", "נמתי", "לו", "לבן", "עזאי", "למדנו", "נבלת", "בהמה", "טהורה", "שמטמאה", "ונבלת", "בהמה", "טמאה", "שמטמאה", "נבלת", "חיה", "טמאה", "שמטמאה"]
def context70bp14 : List String := ["נמתי", "לו", "וכי", "נאמר", "וכל", "חיה", "והלא", "לא", "נאמר", "אלא", "בכל", "החיה", "למהלכי", "כפים", "בחיה", "הוא", "דאתא", "נם", "לי", "ומה", "ישמעאל", "אומר", "בדבר", "הזה"]
abbrev included2134 (wildClean domesticClean : Bool) := wildClean == domesticClean
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((context70bp12.drop 2).take 2 = ["ר'", "יונתן"]) else
  if p = «shimon-b-azzai» then decide ((context70bp12.drop 6).take 2 = ["לבן", "עזאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context70bp14.drop 20).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["חיה", "טהורה", "בכלל", "בהמה", "טהורה"]) ∧
    (included2134 c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c d : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 5 = ["חיה", "טמאה", "בכלל", "בהמה", "טמאה"]) ∧
    (included2134 c (!d) = true ↔ included2134 c d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.WildAnimalsWithinTheCorrespondingClass
