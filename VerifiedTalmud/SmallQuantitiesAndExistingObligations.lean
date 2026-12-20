import VerifiedTalmud.Catalog
/-! 21b:6, 21b:13, 21b:16–17. The first proposal about Rabbi Akiva and Rabbi Shimon would highlight the Rabbis’ narrower view. An express term suffices where they still reject a general assumption for the same amount. Contrast incorporation of permitted food as reported by Rav, Shmuel and Rabbi Yoḥanan with Reish Lakish’s quantity account. Fix a small quantity covered by the wording on the latter account. A general preexisting prohibition would close just that route. The final answer limits the argument to edible items. Neither an explicit quantity nor treatment as a whole determines a threshold for soil by this argument. -/
namespace Talmud.SmallQuantitiesAndExistingObligations
open Catalog

def paragraph6 : List String := ["ובדין", "הוא", "דבעי", "איפלוגי", "בעלמא", "והאי", "דקא", "מיפלגי", "הכא", "להודיעך", "כוחן", "דרבנן", "דאף", "ע\"ג", "דאיכא", "למימר", "הואיל", "ומפרש", "חייב", "סתם", "נמי", "חייב", "קא", "משמע", "לן", "דפטרי"]
def paragraph13 : List String := ["ואי", "ס\"ד", "בעלמא", "כר'", "שמעון", "סבירא", "ליה", "כל", "שהוא", "נמי", "מושבע", "ועומד", "מהר", "סיני", "הוא", "אלא", "לאו", "שמע", "מינה", "בעלמא", "כרבנן", "סבירא", "ליה", "שמע", "מינה:"]
def paragraph16 : List String := ["והרי", "מפרש", "מפרש", "נמי", "כבריה", "דמי"]
def paragraph17 : List String := ["והרי", "עפר", "אלא"]
def context21bp5 : List String := ["שבועה", "שלא", "אוכל", "ואכל", "כל", "שהוא", "חייב", "כו':", "איבעיא", "להו", "ר\"ע", "בכל", "התורה", "כולה", "כר\"ש", "ס\"ל", "דמחייב", "במשהו", "דתניא", "ר\"ש", "אומר", "כל", "שהוא", "למכות", "ולא", "אמרו", "כזית", "אלא", "לענין", "קרבן"]
def context21bp11 : List String := ["ועוד", "תנן", "שבועה", "שלא", "אוכל", "ואכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "חייב", "ור'", "שמעון", "פוטר", "והוינן", "בה", "אמאי", "חייב", "מושבע", "מהר", "סיני", "הוא", "רב", "ושמואל", "ור'", "יוחנן", "דאמרי", "תרוייהו", "בכולל", "דברים", "המותרין", "עם", "דברים", "האסורין"]
def context21bp12 : List String := ["ור\"ל", "אמר", "אי", "אתה", "מוצא", "אלא", "אי", "במפרש", "חצי", "שיעור", "ואליבא", "דרבנן", "אי", "בסתם", "ואליבא", "דר'", "עקיבא", "דאמר", "אדם", "אוסר", "עצמו", "בכל", "שהוא"]
def context22ap1 : List String := ["תיפשוט", "דבעי", "רבא", "שבועה", "שלא", "אוכל", "ואכל", "עפר", "בכמה", "תפשוט", "עד", "דאיכא", "כזית", "כי", "קאמרינן", "במידי", "דבר", "אכילה", "קאמרינן"]
def words : List String := paragraph6 ++ paragraph13 ++ paragraph16 ++ paragraph17

def binds (included smallForbidden specified : Bool) :=
  included || (!smallForbidden && specified)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context21bp5.drop 10).take 1 = ["ר\"ע"]) else
  if p = «shimon-bar-yochai» then decide ((context21bp5.drop 19).take 2 = ["ר\"ש", "אומר"]) else
  if p = «rav» then decide ((context21bp11.drop 22).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context21bp11.drop 23).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context21bp11.drop 24).take 2 = ["ור'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context21bp12.drop 0).take 2 = ["ור\"ל", "אמר"]) else
  false

theorem expressAndDefault (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 6 = ["הואיל", "ומפרש", "חייב", "סתם", "נמי", "חייב"] ∧
     (words.drop 22).take 4 = ["קא", "משמע", "לן", "דפטרי"]) ∧
    (binds false false true ≠ binds false false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem distinctRoutes (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context21bp11.drop 28).take 6 = ["בכולל", "דברים", "המותרין", "עם", "דברים", "האסורין"] ∧
     (context21bp12.drop 6).take 4 = ["אי", "במפרש", "חצי", "שיעור"] ∧
     (words.drop 26).take 7 = ["ואי", "ס\"ד", "בעלמא", "כר'", "שמעון", "סבירא", "ליה"] ∧
     (words.drop 41).take 10 = ["אלא", "לאו", "שמע", "מינה", "בעלמא", "כרבנן", "סבירא", "ליה", "שמע", "מינה:"]) ∧
    (binds true p true ≠ binds false p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem soilOutsideTheDomain (edible explicitAmount whole : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context22ap1.drop 13).take 6 = ["כי", "קאמרינן", "במידי", "דבר", "אכילה", "קאמרינן"] ∧
     (words.drop 53).take 4 = ["מפרש", "נמי", "כבריה", "דמי"] ∧
     (words.drop 57).take 3 = ["והרי", "עפר", "אלא"]) ∧
    ((edible && (explicitAmount || whole)) ≠ (explicitAmount || whole) ↔ edible = false ∧ (explicitAmount = true ∨ whole = true)) := by
  refine ⟨by decide, ?_⟩
  cases edible <;> cases explicitAmount <;> cases whole <;> decide

end Talmud.SmallQuantitiesAndExistingObligations
