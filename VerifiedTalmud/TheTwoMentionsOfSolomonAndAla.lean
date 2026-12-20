import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:18, 35b:27. The arguments concern the senses of Solomon in the Song. Encode sacred by true. The version reported here requires the thousand to have a sacred referent and the bed an ordinary one, reversing the first disposition. After Abaye distinguishes Rabbi Ḥanina bar Idi from the Rabbis, the text considers the latter’s evidence. Requiring an oath when there is an ala leaves the reverse implication open. -/
namespace Talmud.TheTwoMentionsOfSolomonAndAla
open Catalog

def paragraph18 : List String := ["אלא", "ה\"ק", "וי\"א", "זה", "קדש", "וזה", "הוא", "חול", "דמטתו", "ושמואל", "דאמר", "כי\"א"]
def paragraph27 : List String := ["התם", "שבועת", "האלה", "כתיב", "הכי", "קאמר", "אלה", "אין", "אלה", "אלא", "בשבועה", "וכן", "הוא", "אומר", "והשביע", "הכהן", "את", "האשה", "בשבועת", "האלה"]
def context35bp16 : List String := ["כל", "שלמה", "האמורין", "בשה\"ש", "קדש", "שיר", "למי", "שהשלום", "שלו", "חוץ", "מזה", "(שיר", "השירים", "ח,", "יב)", "כרמי", "שלי", "לפני", "האלף", "לך", "שלמה", "שלמה", "לדידיה", "ומאתים", "לנוטרים", "את", "פריו", "רבנן", "וי\"א", "אף", "זה", "חול", "(שיר", "השירים", "ג,", "ז)", "הנה", "מטתו", "שלשלמה", "ששים"]
def context35bp17 : List String := ["אף", "זה", "ולא", "מיבעי", "האיך", "אלא", "הא", "דאמר", "שמואל", "מלכותא", "דקטלא", "חד", "משיתא", "בעלמא", "לא", "מיענשא", "שנאמר", "כרמי", "שלי", "לפני", "האלף", "לך", "שלמה", "למלכותא", "דרקיעא", "ומאתים", "לנוטרים", "את", "פריו", "למלכותא", "דארעא", "שמואל", "לא", "כת\"ק", "ולא", "כי\"א"]
def context35bp24 : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "רבי", "חנינא", "בר", "אידי", "הא", "רבנן", "דתניא", "רבי", "חנינא", "בר", "אידי", "אומר", "הואיל", "ואמרה", "תורה", "השבע", "ואל", "תשבע", "קלל", "ואל", "תקלל", "מה", "השבע", "בשם", "אף", "לא", "תשבע", "בשם", "מה", "קלל", "בשם", "אף", "לא", "תקלל", "בשם"]
def context35bp26 : List String := ["נפקא", "להו", "מדתניא", "אלה", "אין", "אלה", "אלא", "לשון", "שבועה", "וכן", "הוא", "אומר", "(במדבר", "ה,", "כא)", "והשביע", "הכהן", "את", "האשה", "בשבועת", "האלה"]
def words : List String := paragraph18 ++ paragraph27

def compatible (thousand bed : Bool) := thousand && !bed
def accompanied (curse oath : Bool) := !curse || oath

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((context35bp16.drop 18).take 3 = ["האלף", "לך", "שלמה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 3 = ["ושמואל", "דאמר", "כי\"א"]) else
  if p = «abaye» then decide ((context35bp24.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-hanina-bar-idi» then decide ((context35bp24.drop 5).take 4 = ["רבי", "חנינא", "בר", "אידי"]) else
  false

theorem someSay (t b : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context35bp16.drop 36).take 3 = ["הנה", "מטתו", "שלשלמה"] ∧
     (context35bp17.drop 23).take 2 = ["למלכותא", "דרקיעא"] ∧
     (words.drop 2).take 7 = ["וי\"א", "זה", "קדש", "וזה", "הוא", "חול", "דמטתו"]) ∧
    (compatible t b = true ↔ (t,b) = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

theorem accompaniment (c o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-hanina-bar-idi» = true ∧
     (context35bp26.drop 3).take 6 = ["אלה", "אין", "אלה", "אלא", "לשון", "שבועה"] ∧
     (words.drop 12).take 4 = ["התם", "שבועת", "האלה", "כתיב"] ∧
     (words.drop 18).take 5 = ["אלה", "אין", "אלה", "אלא", "בשבועה"]) ∧
    (accompanied c o ≠ accompanied o c ↔ c ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

end Talmud.TheTwoMentionsOfSolomonAndAla
