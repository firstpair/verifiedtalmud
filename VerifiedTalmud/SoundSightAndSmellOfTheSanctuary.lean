import VerifiedTalmud.Catalog
/-! 26a:8–9. The first flag marks a benefit with substance, the second a consecrated item whose purpose is already fulfilled. Sound and sight have no substance, so there is no misuse of consecrated property. Rabbi Yehoshua ben Levi, the middle link, is cited by abbreviation and not linked. Smell after the column of smoke rises is exempt because its commandment is done; before that, smelling has substance and is misuse. -/
namespace Talmud.SoundSightAndSmellOfTheSanctuary
open Catalog

def paragraph8 : List String := ["גופא", "א\"ר", "שמעון", "בן", "פזי", "אמר", "ריב\"ל", "משום", "בר", "קפרא", "קול", "ומראה", "וריח", "אין", "בהן", "משום", "מעילה", "וריח", "אין", "בו", "משום", "מעילה", "והא", "תניא", "המפטם", "את", "הקטורת", "להתלמד", "בה", "או", "למוסרה", "לציבור", "פטור", "להריח", "בה", "חייב", "והמריח", "בה", "פטור", "אלא", "שמעל"]
def paragraph9 : List String := ["אלא", "אמר", "רב", "פפא", "קול", "ומראה", "אין", "בהן", "משום", "מעילה", "לפי", "שאין", "בהן", "ממש", "וריח", "לאחר", "שתעלה", "תמרותו", "אין", "בו", "משום", "מעילה", "הואיל", "ונעשית", "מצותו"]

def words : List String := paragraph8 ++ paragraph9
abbrev meila (hasSubstance purposeDone : Bool) := hasSubstance && !purposeDone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "פזי"]) else
  if p = «bar-kappara» then decide ((words.drop 7).take 3 = ["משום", "בר", "קפרא"]) else
  if p = «rav-pappa» then decide ((words.drop 42).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 10).take 7 = ["קול", "ומראה", "וריח", "אין", "בהן", "משום", "מעילה"]) ∧
    (meila false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 55).take 8 = ["וריח", "לאחר", "שתעלה", "תמרותו", "אין", "בו", "משום", "מעילה"]) ∧
    (meila s true = false ∧ meila true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SoundSightAndSmellOfTheSanctuary
