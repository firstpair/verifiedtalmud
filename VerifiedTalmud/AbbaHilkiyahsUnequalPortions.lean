import VerifiedTalmud.Catalog
/-! 23b:1. The preceding page names Abba Ḥilkiya. Count pieces only. Among positive allocations of the three reported pieces, giving more to the younger leaves a unique division. Later he explains that the older child can eat at home while the younger studies away. As an illustration assume equal piece sizes and let extra be the older child’s prior access, measured in pieces. The narrative gives no prior amount. -/
namespace Talmud.AbbaHilkiyahsUnequalPortions
open Catalog

def words : List String := ["ולא", "אסבר", "להו", "אפיה", "בפניא", "כי", "הוה", "מנקט", "ציבי", "דרא", "ציבי", "ומרא", "בחד", "כתפא", "וגלימא", "בחד", "כתפא", "כולה", "אורחא", "לא", "סיים", "מסאני", "כי", "מטי", "למיא", "סיים", "מסאניה", "כי", "מטא", "להיזמי", "והיגי", "דלינהו", "למניה", "כי", "מטא", "למתא", "נפקא", "דביתהו", "לאפיה", "כי", "מיקשטא", "כי", "מטא", "לביתיה", "עלת", "דביתהו", "ברישא", "והדר", "עייל", "איהו", "והדר", "עיילי", "רבנן", "יתיב", "וכריך", "ריפתא", "ולא", "אמר", "להו", "לרבנן", "תו", "כרוכו", "פלג", "ריפתא", "לינוקי", "לקשישא", "חדא", "ולזוטרא", "תרי"]

abbrev division931 (older younger : Nat) := older + younger = 3 ∧ older < younger ∧ 0 < older

def inPassage (p : Person) : Bool :=
  if p = «abba-hilkiyah» then decide ((words.drop 62).take 3 = ["פלג", "ריפתא", "לינוקי"]) else
  false

theorem textualCase (older younger : Nat) :
    (inPassage «abba-hilkiyah» = true ∧
     (words.drop 62).take 7 = ["פלג", "ריפתא", "לינוקי", "לקשישא", "חדא", "ולזוטרא", "תרי"]) ∧
    (division931 older younger ↔ older = 1 ∧ younger = 2) := by
  refine ⟨by decide, ?_⟩
  unfold division931
  omega

theorem consequence (a b extra : Nat) :
    (inPassage «abba-hilkiyah» = true ∧
     (words.drop 65).take 4 = ["לקשישא", "חדא", "ולזוטרא", "תרי"]) ∧
    (division931 a b → (a + extra = b ↔ extra = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold division931
  omega

end Talmud.AbbaHilkiyahsUnequalPortions
