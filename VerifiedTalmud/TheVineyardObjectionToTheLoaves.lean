import VerifiedTalmud.Catalog
/-! 15b:1, 15b:2. The earlier question treats the primary item’s exemption as entailing exemption of its dependent. With vines first and seeds second, the reported verdict violates that implication. This tests the proposed logical form. Exclude the two named Torah species. A sanction tracking the actor singles out a culpable sower and spares an uninvolved owner. The further version of Rabbi Elazar’s question to Rav concerns combination with the lambs and supplies no corresponding personal sanction. -/
namespace Talmud.TheVineyardObjectionToTheLoaves
open Catalog

def paragraph1 : List String := ["שזרע", "כרמו", "של", "חבירו", "סמדר", "ובא", "מעשה", "לפני", "חכמים", "ואסרו", "את", "הזרעים", "והתירו", "את", "הגפנים", "ואמאי", "לימא", "קל", "וחומר", "הוא", "ומה", "האוסר", "אינו", "נאסר", "הבא", "לאסור", "ולא", "אסר", "אינו", "דין", "שלא", "יתאסר"]
def paragraph2 : List String := ["הכי", "השתא", "התם", "קנבוס", "ולוף", "אסרה", "תורה", "(דתנן", "היתה", "שדהו", "זרועה", "קנבוס", "ולוף", "לא", "יהא", "זורע", "על", "גביהם", "שהן", "עושות", "לשלש", "שנים)", "שאר", "זרעים", "מדרבנן", "הוא", "דאסירי", "האי", "דעביד", "איסורא", "קנסוה", "רבנן", "האי", "דלא", "עביד", "איסורא", "לא", "קנסוה", "רבנן", "אבל", "הכא", "לימא", "ק\"ו"]
def context15bp3 : List String := ["ואיכא", "דמתני", "לה", "אכבשים", "בעא", "מיניה", "רבי", "אלעזר", "מרב", "השוחט", "את", "הכבשים", "לאכול", "כזית", "מהן", "ומלחמן", "מהו"]
def context15ap15 : List String := ["אמר", "ליה", "אף", "בזו", "הלחם", "מפוגל", "והתודה", "אינה", "מפוגלת", "ואמאי", "לימא", "קל", "וחומר", "ומה", "(תודה)", "המפגל", "אין", "מתפגל", "הבא", "לפגל", "ולא", "פיגל", "אינו", "דין", "שלא", "יתפגל"]
def context15ap16 : List String := ["ומי", "אמרינן", "קל", "וחומר", "כי", "האי", "גוונא", "והתניא", "מעשה", "באחד"]
def context15bp4 : List String := ["לאיפגולי", "כבשים", "לא", "קא", "מיבעיא", "לי", "השתא", "כולו", "מלחם", "לא", "מפגלי", "מהן", "ומלחמן", "מיבעיא", "כי", "קא", "מיבעיא", "לי", "לאיפגולי", "לחם", "מי", "מצטרפי", "כבשים", "לאיפגולי", "ללחם", "או", "לא"]
def words : List String := paragraph1 ++ paragraph2

def sanctions (sower owner : Bool) := (sower,owner)
def inequality (first second : Bool) := first || !second

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context15bp3.drop 8).take 2 = ["מרב", "השוחט"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context15bp3.drop 6).take 2 = ["רבי", "אלעזר"]) else
  false

theorem inversion :
    ((context15ap15.drop 4).take 5 = ["הלחם", "מפוגל", "והתודה", "אינה", "מפוגלת"] ∧
     (context15ap16.drop 0).take 7 = ["ומי", "אמרינן", "קל", "וחומר", "כי", "האי", "גוונא"] ∧
     (words.drop 0).take 5 = ["שזרע", "כרמו", "של", "חבירו", "סמדר"] ∧
     (words.drop 9).take 6 = ["ואסרו", "את", "הזרעים", "והתירו", "את", "הגפנים"]) ∧
    (inequality false true = false ∧ inequality true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem responsibility (s o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (context15bp4.drop 20).take 7 = ["מי", "מצטרפי", "כבשים", "לאיפגולי", "ללחם", "או", "לא"] ∧
     (words.drop 54).take 5 = ["שאר", "זרעים", "מדרבנן", "הוא", "דאסירי"] ∧
     (words.drop 59).take 12 = ["האי", "דעביד", "איסורא", "קנסוה", "רבנן", "האי", "דלא", "עביד", "איסורא", "לא", "קנסוה", "רבנן"]) ∧
    (sanctions s o = (true,false) ↔ s = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.TheVineyardObjectionToTheLoaves
