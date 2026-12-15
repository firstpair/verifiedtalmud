import VerifiedTalmud.Catalog
/-! 41a:5. The first flag says the gums were damaged, the second that they were uprooted. Damage that falls short of uprooting is not a blemish for slaughter, in the Temple or outside it. The first flag says tears stream from the eye, the second that they are constant. Tears that are not constant are not a blemish. -/
namespace Talmud.DentedGumsAndTearsThatComeAndGo
open Catalog

def words : List String := ["מתני׳", "ואלו", "שאין", "שוחטין", "עליהן", "לא", "במקדש", "ולא", "במדינה", "חוורור", "והמים", "שאין", "קבועין", "וחוטין", "הפנימיות", "שנפגמו", "אבל", "לא", "שנעקרו", "ובעל", "גרב", "ובעל", "יבלת", "ובעל", "חזזית", "זקן", "וחולה", "ומזוהם", "ושנעבדה", "בו", "עבירה", "ושהמית", "אדם", "ע\"פ", "עד", "אחד", "או", "ע\"פ", "הבעלים"]

abbrev gumsBlemish (damaged uprooted : Bool) : Bool := damaged && uprooted
abbrev tearsBlemish (tears constant : Bool) : Bool := tears && constant

theorem textualCase  :
    ((words.drop 13).take 6 = ["וחוטין", "הפנימיות", "שנפגמו", "אבל", "לא", "שנעקרו"]) ∧
    (gumsBlemish true false = false ∧ gumsBlemish true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 10).take 3 = ["והמים", "שאין", "קבועין"]) ∧
    (tearsBlemish a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DentedGumsAndTearsThatComeAndGo
