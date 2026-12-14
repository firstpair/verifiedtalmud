import VerifiedTalmud.Catalog
/-! 91b:1–3. Assume the described task needs sight and mobility. Each guard can lack one while the pair supplies both. If neither individual has both capacities, a successful combination requires the capacities to be distributed across individuals. -/
namespace Talmud.OrchardGuardsJointCapacity
open Catalog

def paragraph1 : List String := ["בכורות", "נאות", "והושיב", "בו", "שני", "שומרים", "אחד", "חיגר", "ואחד", "סומא", "אמר", "לו", "חיגר", "לסומא", "בכורות", "נאות", "אני", "רואה", "בפרדס", "בא", "והרכיבני", "ונביאם", "לאכלם", "רכב", "חיגר", "על", "גבי", "סומא", "והביאום", "ואכלום"]
def paragraph2 : List String := ["לימים", "בא", "בעל", "פרדס", "אמר", "להן", "בכורות", "נאות", "היכן", "הן", "אמר", "לו", "חיגר", "כלום", "יש", "לי", "רגלים", "להלך", "בהן", "אמר", "לו", "סומא", "כלום", "יש", "לי", "עינים", "לראות", "מה", "עשה", "הרכיב", "חיגר", "על", "גבי", "סומא", "ודן", "אותם", "כאחד"]
def paragraph3 : List String := ["אף", "הקב\"ה", "מביא", "נשמה", "וזורקה", "בגוף", "ודן", "אותם", "כאחד", "שנאמר", "(תהלים", "נ,", "ד)", "יקרא", "אל", "השמים", "מעל", "ואל", "הארץ", "לדין", "עמו", "יקרא", "אל", "השמים", "מעל", "זו", "נשמה", "ואל", "הארץ", "לדין", "עמו", "זה", "הגוף:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev capable (sight mobility : Bool) := sight && mobility

theorem textualCase (s m : Bool) :
    ((words.drop 6).take 4 = ["אחד", "חיגר", "ואחד", "סומא"] ∧
     (words.drop 23).take 5 = ["רכב", "חיגר", "על", "גבי", "סומא"]) ∧
    (capable s false = false ∧ capable false m = false ∧ (capable s m = true ↔ s = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (a b c d : Bool) :
    ((words.drop 64).take 3 = ["ודן", "אותם", "כאחד"] ∧
     (words.drop 69).take 4 = ["מביא", "נשמה", "וזורקה", "בגוף"]) ∧
    ((capable a b = false ∧ capable c d = false) → (capable (a || c) (b || d) = true ↔ (a && d || b && c) = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.OrchardGuardsJointCapacity
