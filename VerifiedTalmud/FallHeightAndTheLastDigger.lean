import VerifiedTalmud.Catalog
/-! 51a:4, 51a:7–9, 51a:12, 51a:15, 51a:21, 51a:26–27, 51a:29. Rav Naḥman reports Rabba bar Avuh’s requirement of humane treatment. In the argument the additional height introduces disfigurement, so promptness alone cannot make it acceptable. The challenge to Rav Naḥman counts ceiling thickness against interior height and excavation toward it. A nine-handbreadth exterior can leave ten inside with one handbreadth of extra excavation. For Rav Naḥman’s standing ox add four handbreadths of belly height. Rolling into the pit supplies no such increment. Compare the two ways of reaching ten. For the candidates in this discussion Rabbi Akiva permits the route through shared land. In public exclude agency for a transgression and separate finishing strokes. Rabbi Yoḥanan supplies simultaneous completion. Rabbi Yehuda HaNasi and the Rabbis both need the opening and digging clauses. Under the proposed redundancy argument a spare clause would require at least one independent use to fall away. The Rabbis select the digger who reaches the threshold. Generalize the nine then one illustration to any two increments whose first subtotal is still short. Rava requires an eligible carcass. The mention of death simultaneously points to the lethal act. In this restricted death case, either condition can independently prevent recovery. -/
namespace Talmud.FallHeightAndTheLastDigger
open Catalog

def paragraph4 : List String := ["אי", "הכי", "נגבה", "טפי", "משום", "דמינוול"]
def paragraph7 : List String := ["ואי", "ס\"ד", "יש", "חבטה", "בפחות", "מי'", "למה", "לי", "עשרה", "א\"ל", "שאני", "בית", "דכל", "פחות", "מעשרה", "לאו", "בית", "הוא"]
def paragraph8 : List String := ["אי", "הכי", "השתא", "נמי", "דהוי", "מאבראי", "עשרה", "דל", "מיניה", "תקרה", "ומעזיבה", "מגואי", "לא", "הוי", "עשרה", "א\"ל", "כגון", "דחק", "מגואי"]
def paragraph9 : List String := ["אי", "הכי", "כי", "לא", "הוי", "נמי", "מאבראי", "עשרה", "משכחת", "לה", "דהוי", "מגואי", "עשרה", "כגון", "דחק", "בה", "טפי"]
def paragraph12 : List String := ["אמרי", "מתני'", "דאיגנדר", "לבור:"]
def paragraph15 : List String := ["אלא", "אי", "סבירא", "לן", "בור", "ברשותו", "פטור", "היכי", "משכחת", "לה", "דחייב", "עליה", "ברה\"ר", "וברה\"ר", "בור", "של", "שני", "שותפין", "היכי", "משכחת", "לה"]
def paragraph21 : List String := ["ורבי", "אמר", "לך", "הנהו", "מיצרך", "צריכי", "כדאמרינן", "ורבנן", "נמי", "מיצרך", "צריכי"]
def paragraph26 : List String := ["וממאי", "דלחיובי", "בתרא", "דלמא", "לחיובי", "קמא"]
def paragraph27 : List String := ["לא", "סלקא", "דעתך", "דאמר", "קרא", "(שמות", "כא,", "לד)", "והמת", "יהיה", "לו", "ההוא", "דקא", "עביד", "מיתה"]
def paragraph29 : List String := ["אמרי", "ולאו", "ממילא", "שמעת", "מינה", "דבההוא", "דעבד", "מיתה", "עסקינן:"]
def context51ap3 : List String := ["ולטעמיך", "נעביד", "עשרה", "אלא", "כר\"נ", "דאמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "אמר", "קרא", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה"]
def context51ap28 : List String := ["והאי", "והמת", "יהיה", "לו", "מבעי", "ליה", "לכדרבא", "דאמר", "רבא", "שור", "פסולי", "המוקדשין", "שנפל", "לבור", "פטור", "שנאמר", "והמת", "יהיה", "לו", "במי", "שהמת", "שלו"]
def context51ap14 : List String := ["גמ׳", "אמרי", "בור", "של", "שני", "שותפין", "היכי", "משכחת", "לה", "הניחא", "אי", "סבירא", "לן", "כר\"ע", "דאמר", "בור", "ברשותו", "חייב", "משכחת", "לה", "בחצר", "של", "שניהם", "ובור", "של", "שניהם", "והפקירו", "רשותן", "ולא", "הפקירו", "בורן"]
def context51ap18 : List String := ["אמר", "רבי", "יוחנן", "כגון", "שעקרו", "שניהן", "חוליא", "בבת", "אחת", "והשלימו", "לעשרה"]
def context51ap2 : List String := ["איתיביה", "בית", "הסקילה", "היה", "גבוה", "שתי", "קומות", "ותני", "עלה", "וקומה", "שלו", "הרי", "כאן", "שלש", "ואי", "סלקא", "דעתך", "יש", "חבטה", "בפחות", "מי'", "למה", "לי", "כולי", "האי"]
def context51ap10 : List String := ["אלא", "היינו", "טעמא", "דר\"נ", "סבר", "מכריסא", "דתורא", "לארעא", "כמה", "הוי", "ארבעה", "אריתא", "דדלאי", "כמה", "הוי", "שיתא", "הא", "עשרה", "אישתכח", "דכי", "קא", "מחבט", "מעשרה", "הוא", "דקא", "מחבט"]
def context51ap16 : List String := ["אי", "דשוו", "שליח", "תרוייהו", "ואמרי", "ליה", "זיל", "כרי", "לן", "ואזל", "כרה", "להו", "אין", "שליח", "לדבר", "עבירה", "ואי", "דכרה", "האי", "חמשה", "והאי", "חמשה", "נסתלקו", "להו", "מעשה", "ראשון"]
def context51ap19 : List String := ["מאי", "רבי", "ומאי", "רבנן", "דתניא", "אחד", "החופר", "בור", "תשעה", "ובא", "אחר", "והשלימה", "לעשרה", "האחרון", "חייב", "רבי", "אומר", "אחר", "אחרון", "למיתה", "ואחר", "שניהם", "לנזקין"]
def context51ap20 : List String := ["מאי", "טעמא", "דרבנן", "דאמר", "קרא", "(שמות", "כא,", "לג)", "כי", "יפתח", "וכי", "יכרה", "אם", "על", "פתיחה", "חייב", "על", "כרייה", "לא", "כל", "שכן", "אלא", "להביא", "כורה", "אחר", "כורה", "שסילק", "מעשה", "ראשון"]
def context51ap22 : List String := ["אלא", "היינו", "טעמא", "דרבנן", "אמר", "קרא", "כי", "יכרה", "איש", "בור", "אחד", "ולא", "שנים"]
def words : List String := paragraph4 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph12 ++ paragraph15 ++ paragraph21 ++ paragraph26 ++ paragraph27 ++ paragraph29

def acceptable (prompt disfiguring : Bool) := prompt && !disfiguring
def inside (outside roof excavation : Nat) := outside + excavation - roof
def impact (rolled : Bool) (pit : Nat) := pit + (if rolled then 0 else 4)
def joint (acceptPrivate privateSite together : Bool) :=
  if privateSite then acceptPrivate else together
def freeText (openingNeeded diggingNeeded : Bool) := !(openingNeeded && diggingNeeded)
def makesDeadly (before addition : Nat) := before < 10 ∧ 10 ≤ before + addition
def recover (ownsCarcass causedDeath : Bool) := ownsCarcass && causedDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context51ap3.drop 5).take 2 = ["דאמר", "ר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((context51ap3.drop 7).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  if p = «rava» then decide ((context51ap28.drop 7).take 2 = ["דאמר", "רבא"]) else
  if p = «rabbi-akiva» then decide ((context51ap14.drop 13).take 1 = ["כר\"ע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context51ap18.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabi» then decide ((words.drop 85).take 3 = ["ורבי", "אמר", "לך"]) else
  false

theorem limit (fast : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (context51ap2.drop 1).take 6 = ["בית", "הסקילה", "היה", "גבוה", "שתי", "קומות"] ∧
     (words.drop 0).take 6 = ["אי", "הכי", "נגבה", "טפי", "משום", "דמינוול"]) ∧
    ((acceptable fast false ≠ acceptable fast true ↔ fast = true) ∧ acceptable true true = false) := by
  refine ⟨by decide, ?_⟩
  cases fast <;> decide

theorem clearance (outer roof dug : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 6 = ["דכל", "פחות", "מעשרה", "לאו", "בית", "הוא"] ∧
     (words.drop 31).take 4 = ["דל", "מיניה", "תקרה", "ומעזיבה"] ∧
     (words.drop 56).take 4 = ["כגון", "דחק", "בה", "טפי"]) ∧
    ((10 ≤ inside outer roof dug ↔ 10 + roof ≤ outer + dug) ∧ inside 9 roof (roof+1) = 10) := by
  refine ⟨by decide, ?_⟩
  unfold inside
  omega

theorem rolling (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (context51ap10.drop 5).take 6 = ["מכריסא", "דתורא", "לארעא", "כמה", "הוי", "ארבעה"] ∧
     (words.drop 61).take 3 = ["מתני'", "דאיגנדר", "לבור:"]) ∧
    ((10 ≤ impact false d ∧ impact true d < 10) ↔ 6 ≤ d ∧ d < 10) := by
  refine ⟨by decide, ?_⟩
  simp [impact] <;> omega

theorem jointPit (site together : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context51ap16.drop 12).take 4 = ["אין", "שליח", "לדבר", "עבירה"] ∧
     (words.drop 77).take 8 = ["וברה\"ר", "בור", "של", "שני", "שותפין", "היכי", "משכחת", "לה"]) ∧
    ((joint false site together = true ↔ site = false ∧ together = true) ∧ (joint true site together ≠ joint false site together ↔ site = true)) := by
  refine ⟨by decide, ?_⟩
  cases site <;> cases together <;> decide

theorem spare (opening digging : Bool) :
    (inPassage «rabi» = true ∧
     (context51ap20.drop 8).take 4 = ["כי", "יפתח", "וכי", "יכרה"] ∧
     (context51ap22.drop 10).take 3 = ["אחד", "ולא", "שנים"] ∧
     (words.drop 88).take 8 = ["הנהו", "מיצרך", "צריכי", "כדאמרינן", "ורבנן", "נמי", "מיצרך", "צריכי"]) ∧
    ((freeText opening digging = true ↔ opening = false ∨ digging = false) ∧ freeText true true = false) := by
  refine ⟨by decide, ?_⟩
  cases opening <;> cases digging <;> decide

theorem causation (a b : Nat) :
    ((context51ap19.drop 5).take 10 = ["אחד", "החופר", "בור", "תשעה", "ובא", "אחר", "והשלימה", "לעשרה", "האחרון", "חייב"] ∧
     (words.drop 99).take 3 = ["דלמא", "לחיובי", "קמא"] ∧
     (words.drop 113).take 4 = ["ההוא", "דקא", "עביד", "מיתה"]) ∧
    (a < 10 → 10 ≤ a+b → ¬ makesDeadly 0 a ∧ makesDeadly a b) := by
  refine ⟨by decide, ?_⟩
  unfold makesDeadly
  omega

theorem carcass (owns lethal : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 118).take 8 = ["ולאו", "ממילא", "שמעת", "מינה", "דבההוא", "דעבד", "מיתה", "עסקינן:"]) ∧
    ((recover owns lethal = true ↔ owns = true ∧ lethal = true) ∧ recover false lethal = recover owns false) := by
  refine ⟨by decide, ?_⟩
  cases owns <;> cases lethal <;> decide

end Talmud.FallHeightAndTheLastDigger
