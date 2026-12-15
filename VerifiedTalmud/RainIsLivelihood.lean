import VerifiedTalmud.Catalog
/-! 2b:1–2. Rabbi Yoḥanan lists three keys: rain, childbirth and the resurrection of the dead, the last derived from Ezekiel 37:13. The West adds livelihood, making four. Rain is livelihood, so not adding it leaves his count as it was. -/
namespace Talmud.RainIsLivelihood
open Catalog

def paragraph1 : List String := ["אליה", "אלהים", "ויפתח", "את", "רחמה", "מפתח", "של", "תחיית", "המתים", "מנין", "דכתיב", "(יחזקאל", "לז,", "יג)", "וידעתם", "כי", "אני", "ה'", "בפתחי", "את", "קברותיכם"]
def paragraph2 : List String := ["במערבא", "אמרי", "אף", "מפתח", "של", "פרנסה", "דכתיב", "(תהלים", "קמה,", "טז)", "פותח", "את", "ידך", "וגו'", "ור'", "יוחנן", "מאי", "טעמא", "לא", "קא", "חשיב", "להא", "אמר", "לך", "גשמים", "היינו", "פרנסה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev keys (listed : Nat) (addLivelihood : Bool) : Nat := if addLivelihood then listed + 1 else listed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["מפתח", "של", "תחיית", "המתים", "מנין"]) ∧
    (k = 3 → keys k true = 4) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (k : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 3 = ["גשמים", "היינו", "פרנסה:"]) ∧
    (keys k false = k) := by
  refine ⟨by decide, ?_⟩
  simp [keys]

end Talmud.RainIsLivelihood
