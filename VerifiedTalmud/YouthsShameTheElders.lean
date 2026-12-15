import VerifiedTalmud.Catalog
/-! 97a:8. The first flag marks youths shaming elders, the second elders standing before youths; Rabbi Nehorai’s sign needs both. The first flag marks a daughter rising against her mother, the second a bride against her mother-in-law; the baraita lists both together. -/
namespace Talmud.YouthsShameTheElders
open Catalog

def words : List String := ["תניא", "ר'", "נהוראי", "אומר", "דור", "שבן", "דוד", "בא", "בו", "נערים", "ילבינו", "פני", "זקנים", "וזקנים", "יעמדו", "לפני", "נערים", "ובת", "קמה", "באמה", "וכלה", "בחמותה", "ופני", "הדור", "כפני", "כלב", "ואין", "הבן", "מתבייש", "מאביו"]

abbrev messianicSign (youthsShame eldersStand : Bool) : Bool := youthsShame && eldersStand
abbrev householdRebels (daughter bride : Bool) : Bool := daughter && bride

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehorai» then decide ((words.drop 2).take 1 = ["נהוראי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-nehorai» = true ∧
     (words.drop 9).take 8 = ["נערים", "ילבינו", "פני", "זקנים", "וזקנים", "יעמדו", "לפני", "נערים"]) ∧
    (messianicSign true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-nehorai» = true ∧
     (words.drop 17).take 5 = ["ובת", "קמה", "באמה", "וכלה", "בחמותה"]) ∧
    (householdRebels true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YouthsShameTheElders
