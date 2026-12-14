import VerifiedTalmud.Catalog
/-! 132a:11–12. The first flag means the husband transfers the property to his sons through her, the second that he divides it before her and she is silent. The third flag is false for Rav, who requires her participation. With the third flag true the rule is Shmuel’s: her silence at the division is enough. Rabbi Yosei son of Rabbi Ḥanina’s third reading is not modeled. -/
namespace Talmud.GiftOrContractTorn
open Catalog

def paragraph11 : List String := ["תנן", "התם", "הכותב", "נכסיו", "לבניו", "וכתב", "לאשתו", "קרקע", "כל", "שהוא", "אבדה", "כתובתה", "משום", "דכתב", "לה", "קרקע", "כל", "שהוא", "אבדה", "כתובתה"]
def paragraph12 : List String := ["אמר", "רב", "במזכה", "להן", "על", "ידה", "ושמואל", "אמר", "במחלק", "לפניה", "והיא", "שותקת", "רבי", "יוסי", "בר'", "חנינא", "אמר", "באומר", "לה", "טלי", "קרקע", "זו", "בכתובתיך"]

def words : List String := paragraph11 ++ paragraph12
abbrev forfeits (actsForSons silentAtDivision followsShmuel : Bool) := actsForSons || (followsShmuel && silentAtDivision)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 20).take 3 = ["אמר", "רב", "במזכה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 1 = ["ושמואל"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 7 = ["וכתב", "לאשתו", "קרקע", "כל", "שהוא", "אבדה", "כתובתה"]) ∧
    (forfeits a s false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 4 = ["במחלק", "לפניה", "והיא", "שותקת"]) ∧
    (forfeits a true true = true ∧ forfeits false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GiftOrContractTorn
