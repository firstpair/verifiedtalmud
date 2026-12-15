import VerifiedTalmud.Catalog
/-! 55a:2. That he is not concerned about the appearance of arrogance, letting anyone act like a scholar; the flags mark his view and the Ninth of Av case. On the groom’s first night Rabban Shimon ben Gamliel says not everyone who wants to take the name may, which shows a concern for arrogance; the Gemara goes on to reverse the attributions. רשב"ג in these mishnayot is taken as Rabban Shimon ben Gamliel II. -/
namespace Talmud.NoConcernForArrogance
open Catalog

def words : List String := ["ובכל", "מקום", "ת\"ח", "וכו':", "למימרא", "דרשב\"ג", "סבר", "לא", "חיישינן", "ליוהרא", "ורבנן", "סברי", "חיישינן", "ליוהרא", "והא", "איפכא", "שמעינן", "להו", "דתנן", "חתן", "אם", "ירצה", "לקרות", "קרית", "שמע", "לילה", "הראשון", "קורא", "רשב\"ג", "אמר", "לא", "כל", "הרוצה", "ליטול", "את", "השם", "יטול"]

abbrev concern (rsbgView ninthOfAv : Bool) : Bool := rsbgView && !ninthOfAv

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 5).take 1 = ["דרשב\"ג"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 3 = ["לא", "חיישינן", "ליוהרא"]) ∧
    (concern true true = false ∧ concern false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 30).take 7 = ["לא", "כל", "הרוצה", "ליטול", "את", "השם", "יטול"]) ∧
    (concern true false = true ∧ concern false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NoConcernForArrogance
