import VerifiedTalmud.Catalog
/-! 94a:6, 94a:11, 94a:16. Abaye treats the gesture on the ramp as honor to the high priest. Assume the usual conditions in the live case and allow an independent ceremonial reason. Assume full batches and twelve showbread loaves. Both festival loaves are handled singly throughout. The showbread pairs share only the baking. Count each kneading and each baking once. Compare Rabbi Ḥanina’s open box with Rabbi Yoḥanan’s rocking ship. The next reply allows forming a special place, so the broad base is decisive only without that accommodation. -/
namespace Talmud.ThreeQuestionsAcrossTheChapterBreak
open Catalog

def paragraph6 : List String := ["וסמיכה", "בשחוטין", "ליתא", "והתנן", "בזמן", "שכהן", "גדול", "רוצה", "להקטיר", "היה", "עולה", "בכבש", "והסגן", "בימינו", "הגיע", "למחצית", "הכבש", "אחז", "סגן", "בימינו", "והעלהו", "והושיט", "לו", "הראשון", "הראש", "והרגל", "סומך", "עליהם", "וזורקן"]
def paragraph11 : List String := ["מתני׳", "שתי", "הלחם", "נילושות", "אחת", "אחת", "ונאפות", "אחת", "אחת", "לחם", "הפנים", "נילושות", "אחת", "אחת", "ונאפות", "שתים", "שתים", "ובדפוס", "היה", "עושה", "אותן", "כשהוא", "רודן", "נותנן", "לדפוס", "כדי", "שלא", "יתקלקלו:"]
def paragraph16 : List String := ["איתמר", "לחם", "הפנים", "כיצד", "עושין", "אותו"]
def context94ap9 : List String := ["אמר", "אביי", "התם", "משום", "כבודו", "דכהן", "גדול:"]
def context94bp1 : List String := ["רבי", "חנינא", "אמר", "כמין", "תיבה", "פרוצה", "ר'", "יוחנן", "אמר", "כמין", "ספינה", "רוקדת"]
def context94bp2 : List String := ["בשלמא", "למאן", "דאמר", "כמין", "תיבה", "פרוצה", "היינו", "דהוו", "יתבי", "בזיכין", "אלא", "למאן", "דאמר", "כמין", "ספינה", "רוקדת", "היכי", "הוו", "יתבי", "בזיכין", "מקום", "עביד", "להו"]
def words : List String := paragraph6 ++ paragraph11 ++ paragraph16

def gesture (live ceremonial : Bool) := live || ceremonial
def cupsSupported (flat specialPlace : Bool) := flat || specialPlace

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context94ap9.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context94bp1.drop 0).take 6 = ["רבי", "חנינא", "אמר", "כמין", "תיבה", "פרוצה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context94bp1.drop 7).take 5 = ["יוחנן", "אמר", "כמין", "ספינה", "רוקדת"]) else
  false

theorem honor (live c : Bool) :
    (inPassage «abaye» = true ∧
     (context94ap9.drop 2).take 5 = ["התם", "משום", "כבודו", "דכהן", "גדול:"] ∧
     (words.drop 21).take 8 = ["והושיט", "לו", "הראשון", "הראש", "והרגל", "סומך", "עליהם", "וזורקן"]) ∧
    (gesture live c ≠ live ↔ live = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases live <;> cases c <;> decide

theorem batches (pairs : Nat) :
    ((words.drop 32).take 6 = ["נילושות", "אחת", "אחת", "ונאפות", "אחת", "אחת"] ∧
     (words.drop 38).take 8 = ["לחם", "הפנים", "נילושות", "אחת", "אחת", "ונאפות", "שתים", "שתים"]) ∧
    (2 * pairs = 12 → 2 + 2 + 12 + pairs = 22 ∧ 12 - pairs = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem shape (p : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context94bp2.drop 20).take 3 = ["מקום", "עביד", "להו"] ∧
     (words.drop 58).take 5 = ["לחם", "הפנים", "כיצד", "עושין", "אותו"]) ∧
    (cupsSupported true p ≠ cupsSupported false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThreeQuestionsAcrossTheChapterBreak
