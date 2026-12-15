import VerifiedTalmud.Catalog
/-! 7a:19–21. The flags mark that he would cause a punishment and that it would fall on another person. “Punishment, even for the righteous, is not good”: both together make it wrong. The flags mark that the kings of East and West put on their crowns and that they bow to the sun. When both happen, He is angry at once. -/
namespace Talmud.NoCursingTheHereticAtTheMomentOfAnger
open Catalog

def paragraph19 : List String := ["ההוא", "צדוקי", "דהוה", "בשבבותיה", "דר'", "יהושע", "בן", "לוי", "הוה", "קא", "מצער", "ליה", "טובא", "בקראי", "יומא", "חד", "שקל", "תרנגולא", "ואוקמיה", "בין", "כרעי'", "דערסא", "ועיין", "ביה", "סבר", "כי", "מטא", "ההיא", "שעתא", "אלטייה", "כי", "מטא", "ההיא", "שעתא", "ניים", "אמר", "ש\"מ", "לאו", "אורח", "ארעא", "למעבד", "הכי", "(תהלים", "קמה,", "ט)", "ורחמיו", "על", "כל", "מעשיו", "כתיב"]
def paragraph20 : List String := ["וכתיב", "(משלי", "יז,", "כו)", "גם", "ענוש", "לצדיק", "לא", "טוב"]
def paragraph21 : List String := ["תנא", "משמיה", "דר'", "מאיר", "בשעה", "שהחמה", "זורחת", "וכל", "מלכי", "מזרח", "ומערב", "מניחים", "כתריהם", "בראשיהם", "ומשתחוים", "לחמה", "מיד", "כועס", "הקב\"ה:"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev causingPunishmentWrong (causesPunishment ofAnother : Bool) : Bool := causesPunishment && ofAnother
abbrev godAngered (kingsCrowned bowToSun : Bool) : Bool := kingsCrowned && bowToSun

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-meir» then decide ((words.drop 62).take 1 = ["מאיר"]) else
  false

theorem textualCase (c o : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 54).take 5 = ["גם", "ענוש", "לצדיק", "לא", "טוב"]) ∧
    (causingPunishmentWrong c o = true ↔ c = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

theorem consequence (k b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 73).take 4 = ["ומשתחוים", "לחמה", "מיד", "כועס"]) ∧
    (godAngered k b = true ↔ k = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

end Talmud.NoCursingTheHereticAtTheMomentOfAnger
