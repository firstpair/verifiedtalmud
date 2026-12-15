import VerifiedTalmud.Catalog
/-! 105b:3–4. The first flag marks a carrier of little strength, the second passage over an area of uncertain impurity. One carried on a weak person or animal there is impure, since the carrier may move bones beneath. The first flag marks a person whose knees knock when someone rides on him, the second an animal that drops dung when ridden. Reish Lakish defines the weak person; the school of Rabbi Yannai the weak animal. ר"ל is read as Reish Lakish. -/
namespace Talmud.WeakCarrierInTheBeitHaperas
open Catalog

def paragraph3 : List String := ["תנן", "התם", "המהלך", "בבית", "הפרס", "על", "גבי", "אבנים", "שיכול", "להסיט", "על", "האדם", "ועל", "הבהמה", "שכוחן", "רע", "טמא"]
def paragraph4 : List String := ["ה\"ד", "אדם", "שכוחו", "רע", "אמר", "ר\"ל", "כל", "שרוכבו", "וארכבותיו", "נוקשות", "ה\"ד", "בהמה", "שכוחה", "רע", "אמרי", "דבי", "ר'", "ינאי", "כל", "שרוכבה", "מטילה", "גללים"]

def words : List String := paragraph3 ++ paragraph4
abbrev impureCarried (weakCarrier inBeitHaperas : Bool) : Bool := weakCarrier && inBeitHaperas
abbrev weakCarrier (kneesKnock dropsDung : Bool) : Bool := kneesKnock || dropsDung

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 4 = ["אמר", "ר\"ל", "כל", "שרוכבו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 7 = ["על", "האדם", "ועל", "הבהמה", "שכוחן", "רע", "טמא"]) ∧
    (impureCarried true true = true ∧ impureCarried false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 4 = ["כל", "שרוכבו", "וארכבותיו", "נוקשות"]) ∧
    (weakCarrier true d = true ∧ weakCarrier false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WeakCarrierInTheBeitHaperas
