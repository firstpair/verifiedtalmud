import VerifiedTalmud.Catalog
/-! 24b:9–10. The meat goes out to be burned, implying that non-sacred animals slaughtered in the Courtyard are burned. The first flag marks the ruling of this mishna; the second that the animal was slaughtered. Before slaughter it goes out to graze; after slaughter it is buried, not burned. Rabbi Elazar calls it a break: whoever taught one did not teach the other. He is taken to be the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.ConflictingRulingsOnSlaughteredMeat
open Catalog

def paragraph9 : List String := ["אם", "משנשחט", "נודע", "כו':", "קתני", "הבשר", "יצא", "לבית", "השרפה", "אלמא", "חולין", "שנשחטו", "בעזרה", "בשריפה"]
def paragraph10 : List String := ["ורמינהי", "אשם", "ודאי", "אינו", "כן", "אם", "עד", "שלא", "נשחט", "יצא", "וירעה", "בעדר", "משנשחט", "ה\"ז", "יקבר", "א\"ר", "אלעזר", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]

def words : List String := paragraph9 ++ paragraph10
abbrev burnedNotBuried (firstMishna slaughtered : Bool) := firstMishna && slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 2 = ["א\"ר", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 5 = ["קתני", "הבשר", "יצא", "לבית", "השרפה"]) ∧
    (burnedNotBuried true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 7 = ["אם", "עד", "שלא", "נשחט", "יצא", "וירעה", "בעדר"]) ∧
    (burnedNotBuried false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConflictingRulingsOnSlaughteredMeat
