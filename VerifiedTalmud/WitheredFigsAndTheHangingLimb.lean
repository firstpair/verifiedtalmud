import VerifiedTalmud.Catalog
/-! 127b:6, 127b:8–10, 127b:11–12, 127b:13–14, 127b:15. Assume the remaining conditions. The first coordinate requires falling away. The second admits a limb that cannot heal even while a thread still joins it. Rabbi Yitzḥak keeps intended drying distinct from completed drying. With the cut already made, loss of food status separates the cases exactly for produce like the vegetables here. The suggested support concerns edible dried figs in the report of Rav Ḥiyya bar Ashi from Shmuel. Restrict to edible dried fruit. A source allowing a dried stalk satisfies either the stricter policy or the reading proposed in support of Shmuel. Only a still fresh stalk distinguishes the policies. In the reply a broken branch is detached in both domains. Dried fruit on the tree can still be attached for Shabbat and detached for impurity as in the report from Shmuel. Compare Rabbi Meir and Rabbi Shimon using the proposed role of the body as a handle for the loose limb. Only blood reaching the body without reaching the limb directly makes that role decisive. -/
namespace Talmud.WitheredFigsAndTheHangingLimb
open Catalog

def paragraph6 : List String := ["תניא", "נמי", "הכי", "האבר", "והבשר", "המדולדלין", "בבהמה", "ומעורין", "בחוט", "השערה", "יכול", "יטמאו", "טומאת", "נבלה", "תלמוד", "לומר", "יפול", "עד", "שיפול", "ואפילו", "הכי", "טומאת", "אוכלין", "מיטמו"]
def paragraph8 : List String := ["לימא", "מסייע", "ליה", "ירקות", "שצמקו", "באיביהן", "כגון", "הכרוב", "והדלעת", "אין", "מטמאין", "טומאת", "אוכלין", "קצצן", "ויבשן", "מטמאין", "טומאת", "אוכלין"]
def paragraph9 : List String := ["קצצן", "ויבשן", "ס\"ד", "עץ", "בעלמא", "הוא", "וא\"ר", "יצחק", "בעל", "מנת", "ליבשן"]
def paragraph10 : List String := ["טעמא", "דכרוב", "ודלעת", "הוא", "כיון", "דיבשן", "לאו", "בני", "אכילה", "נינהו", "הא", "שאר", "פירות", "מטמאי"]
def paragraph11 : List String := ["היכי", "דמי", "אי", "דיבשן", "הן", "ועוקציהן", "פשיטא", "אלא", "לאו", "בלא", "עוקציהן"]
def paragraph12 : List String := ["לעולם", "הן", "ועוקציהן", "וקצצן", "על", "מנת", "ליבשן", "איצטריכא", "ליה"]
def paragraph13 : List String := ["ת\"ש", "אילן", "שנפשח", "ובו", "פירות", "הרי", "הן", "כתלושין", "יבשו", "הרי", "הן", "כמחוברין", "מאי", "לאו", "מה", "תלושין", "לכל", "דבריהן", "אף", "מחוברין", "לכל", "דבריהן"]
def paragraph14 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא:"]
def paragraph15 : List String := ["נשחטה", "הבהמה", "[וכו']:", "במאי", "קא", "מיפלגי"]
def context127bp7 : List String := ["מסייע", "ליה", "לרב", "חייא", "בר", "אשי", "דאמר", "רב", "חייא", "בר", "אשי", "אמר", "שמואל", "תאנים", "שצמקו", "באיביהן", "מטמאות", "טומאת", "אוכלין", "והתולש", "מהן", "בשבת", "חייב", "חטאת"]
def context127bp1 : List String := ["נשחטה", "הבהמה", "הוכשרו", "בדמיה", "דברי", "רבי", "מאיר", "רבי", "שמעון", "אומר", "לא", "הוכשרו"]
def context127bp16 : List String := ["אמר", "רבה", "בבהמה", "נעשית", "יד", "לאבר", "קמיפלגי", "מר", "סבר", "אין", "בהמה", "נעשית", "יד", "לאבר", "ומר", "סבר", "בהמה", "נעשית", "יד", "לאבר"]
def context127bp5 : List String := ["לעולם", "דאין", "מעלין", "ארוכה", "ושאני", "טומאת", "נבלה", "דרחמנא", "אמר", "(ויקרא", "יא,", "לז)", "כי", "יפול", "עד", "שיפול"]
def words : List String := paragraph6 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def loose (fallen canHeal : Bool) := (fallen, fallen || !canHeal)
def stillFood (dried keeps : Bool) := !dried || keeps
def supports (needsDryStalk dryStalk : Bool) := !needsDryStalk || dryStalk
def attached (brokenBranch sabbath : Bool) := !brokenBranch && sabbath
def prepared (directHit bodyHit handle : Bool) := directHit || (bodyHit && handle)

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((context127bp7.drop 7).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((context127bp7.drop 11).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 48).take 2 = ["וא\"ר", "יצחק"]) else
  if p = «rabbi-meir» then decide ((context127bp1.drop 4).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((context127bp1.drop 7).take 3 = ["רבי", "שמעון", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((context127bp16.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem thread (f h : Bool) :
    ((context127bp5.drop 1).take 3 = ["דאין", "מעלין", "ארוכה"] ∧
     (words.drop 7).take 3 = ["ומעורין", "בחוט", "השערה"] ∧
     (words.drop 17).take 7 = ["עד", "שיפול", "ואפילו", "הכי", "טומאת", "אוכלין", "מיטמו"]) ∧
    (loose f h = (false,true) ↔ f = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem intention (k : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 27).take 6 = ["ירקות", "שצמקו", "באיביהן", "כגון", "הכרוב", "והדלעת"] ∧
     (words.drop 50).take 3 = ["בעל", "מנת", "ליבשן"] ∧
     (words.drop 59).take 8 = ["לאו", "בני", "אכילה", "נינהו", "הא", "שאר", "פירות", "מטמאי"]) ∧
    (stillFood false k ≠ stillFood true k ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem stalk (r d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 74).take 4 = ["אלא", "לאו", "בלא", "עוקציהן"] ∧
     (words.drop 78).take 3 = ["לעולם", "הן", "ועוקציהן"]) ∧
    (supports r true = true ∧ (supports true d ≠ supports false d ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem domains (b : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 88).take 7 = ["אילן", "שנפשח", "ובו", "פירות", "הרי", "הן", "כתלושין"] ∧
     (words.drop 111).take 4 = ["הא", "כדאיתא", "והא", "כדאיתא:"]) ∧
    (attached b false = false ∧ (attached b true ≠ attached b false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem blood (l b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 115).take 6 = ["נשחטה", "הבהמה", "[וכו']:", "במאי", "קא", "מיפלגי"]) ∧
    (prepared l b true ≠ prepared l b false ↔ b = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

end Talmud.WitheredFigsAndTheHangingLimb
