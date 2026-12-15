import VerifiedTalmud.Catalog
/-! 15b:9–10. If one slaughtered a lamb intending to eat of “its fellow” the next day: does “fellow” mean the other lamb, which does not render piggul, or the bread? Rabbi Elazar, a disciple of Rav, is the Amora Rabbi Elazar ben Pedat. Rabbi Abba Zuti has no catalog entry. The first flag is that “fellow” means the other lamb; the second that he said so explicitly. Perhaps there he said explicitly “its fellow lamb”. The first flag is that “fellow” means the other lamb; the second that he said so explicitly. -/
namespace Talmud.RabbiElazarAsksRav
open Catalog

def paragraph9 : List String := ["רבי", "אבא", "זוטי", "בעי", "לה", "הכי", "בעא", "מיניה", "ר'", "אלעזר", "מרב", "השוחט", "את", "הכבש", "לאכול", "כזית", "מחבירו", "למחר", "מהו", "חבירו", "כבש", "משמע", "ולא", "מפגל", "או", "דלמא", "לחם", "משמע", "ומפגל", "ליה"]
def paragraph10 : List String := ["אמר", "ליה", "תניתוה", "שחט", "אחד", "מן", "הכבשים", "לאכול", "ממנו", "למחר", "הוא", "פיגול", "וחבירו", "כשר", "לאכול", "מחבירו", "למחר", "שניהם", "כשרים", "אלמא", "חבירו", "כבש", "משמע", "דלמא", "דפריש", "ואמר", "חבירו", "כבש:"]

def words : List String := paragraph9 ++ paragraph10
abbrev bothFit (otherLamb explicit : Bool) : Bool := otherLamb || explicit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 2 = ["ר'", "אלעזר"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["מרב"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 5 = ["חבירו", "כבש", "משמע", "ולא", "מפגל"]) ∧
    (bothFit true e = true ∧ bothFit false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 53).take 4 = ["דלמא", "דפריש", "ואמר", "חבירו"]) ∧
    (bothFit o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RabbiElazarAsksRav
