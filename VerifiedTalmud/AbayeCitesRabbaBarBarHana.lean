import VerifiedTalmud.Catalog
/-! 13a:17. The number counts the tradents, the flag that Abaye quotes them. Abaye cites Rabba bar bar Ḥana, who cites Rabbi Yoḥanan: three in all. The flags mark a general rule and a qualification. “They taught only…” limits the mishna, so its rule is not general. -/
namespace Talmud.AbayeCitesRabbaBarBarHana
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "ולאו", "איתמר", "עלה", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "לא", "שנו", "אלא"]

abbrev chainLength (links : Nat) (quoted : Bool) : Nat := if quoted then links + 1 else links
abbrev unrestricted (ruleGeneral qualified : Bool) : Bool := ruleGeneral && !qualified

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 7).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) ∧
    (chainLength 2 true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 3 = ["לא", "שנו", "אלא"]) ∧
    (unrestricted true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeCitesRabbaBarBarHana
