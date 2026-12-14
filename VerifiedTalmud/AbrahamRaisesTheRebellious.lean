import VerifiedTalmud.Catalog
/-! 19a:9–10. The first flag marks the golden altar’s thin gold covering, the second a person full of mitzvot. If fire did not prevail over the altar with a dinar’s thickness of gold, all the more over sinners who, as Reish Lakish reads the verse, are full of mitzvot like a pomegranate. The first flag marks a Jew, the second one who had relations with a gentile woman. Abraham brings up the sinners of Israel judged for a time, except one who had relations with a gentile woman, whom he does not recognize. -/
namespace Talmud.AbrahamRaisesTheRebellious
open Catalog

def paragraph9 : List String := ["מה", "מזבח", "הזהב", "שאין", "עליו", "אלא", "כעובי", "דינר", "זהב", "עמד", "כמה", "שנים", "ולא", "שלטה", "בו", "האור", "פושעי", "ישראל", "שמליאין", "מצות", "כרמון", "שנאמר", "(שיר", "השירים", "ו,", "ז)", "כפלח", "הרמון", "רקתך", "ואמר", "ר\"ש", "בן", "לקיש", "אל", "תיקרי", "רקתך", "אלא", "ריקתיך", "שאפי'", "ריקנין", "שבך", "מליאין", "מצות", "כרמון", "עאכ\"ו"]
def paragraph10 : List String := ["אלא", "הא", "דכתיב", "עוברי", "בעמק", "הבכא", "ההוא", "דמחייבי", "ההיא", "שעתא", "בגיהנם", "ואתי", "אברהם", "אבינו", "ומסיק", "להו", "ומקבל", "להו", "בר", "מישראל", "שבא", "על", "בת", "עובד", "כוכבים", "דמשכה", "ערלתו", "ולא", "מבשקר", "ליה"]

def words : List String := paragraph9 ++ paragraph10
abbrev spared (coveredThin fullOfMitzvot : Bool) := coveredThin || fullOfMitzvot
abbrev rescued (israelite withGentile : Bool) := israelite && !withGentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 32).take 1 = ["לקיש"]) else
  if p = «abraham» then decide ((words.drop 57).take 2 = ["אברהם", "אבינו"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 39).take 5 = ["ריקנין", "שבך", "מליאין", "מצות", "כרמון"]) ∧
    (spared true f = true ∧ spared false true = true ∧ spared false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 63).take 7 = ["בר", "מישראל", "שבא", "על", "בת", "עובד", "כוכבים"]) ∧
    (rescued true false = true ∧ rescued true true = false ∧ rescued false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AbrahamRaisesTheRebellious
