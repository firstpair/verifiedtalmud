import VerifiedTalmud.Catalog
/-! 11a:2–3. The first flag says the work is a craftsman’s, the second that the day is an intermediate day of a Festival. Simple traps are a layman’s work and permitted; nets are a craftsman’s work and forbidden. Ḥiyya bar Ashi, Rav’s student, is taken to be Rav Ḥiyya bar Ashi. The first flag says a new oven is built, the second that it is summer. In summer the oven dries in time for use on the Festival and is permitted; in the rainy season it is not. -/
namespace Talmud.SimpleTrapsAndSummerOvens
open Catalog

def paragraph2 : List String := ["רב", "שרא", "לחייא", "בר", "אשי", "למיגדל", "אוהרי", "בחולא", "דמועדא", "מאי", "טעמא", "מעשה", "הדיוט", "הוא", "אבל", "איזלי", "אסור", "מאי", "טעמא", "מעשה", "אומן", "הוא"]
def paragraph3 : List String := ["רב", "יהודה", "שרא", "לאמי", "תנורא", "למיגדל", "תנורי", "ולרב'", "בר", "עשבי", "למיגדל", "מהולתא", "איני", "והא", "תני", "רבה", "בר", "שמואל", "ושוין", "שאין", "גודלין", "תנור", "לכתחילה", "לא", "קשיא", "כאן", "בימות", "החמה", "כאן", "בימות", "הגשמים:"]

def words : List String := paragraph2 ++ paragraph3
abbrev weavingAllowed (craftsmanWork intermediateDay : Bool) := !intermediateDay || !craftsmanWork
abbrev ovenAllowed (newOven summer : Bool) := !newOven || summer

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "שרא", "לחייא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 2).take 3 = ["לחייא", "בר", "אשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 4 = ["רב", "יהודה", "שרא", "לאמי"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 36).take 4 = ["תני", "רבה", "בר", "שמואל"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 9).take 5 = ["מאי", "טעמא", "מעשה", "הדיוט", "הוא"]) ∧
    (weavingAllowed c d = false ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (n s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 45).take 7 = ["לא", "קשיא", "כאן", "בימות", "החמה", "כאן", "בימות"]) ∧
    (ovenAllowed n s = false ↔ n = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.SimpleTrapsAndSummerOvens
