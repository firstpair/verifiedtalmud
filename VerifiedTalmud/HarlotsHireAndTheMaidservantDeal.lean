import VerifiedTalmud.Catalog
/-! 29a:15. The number is how many lambs were given. Even if he gave one hundred lambs for one act, every one of them is forbidden. The flag says the lamb was given so the maidservant would lie with his slave. Rabbi says it is not a harlot’s hire; the Rabbis say it is. The text reads רבי with מאיר in parentheses, marking the word as deleted, so the speaker is taken to be Rabbi (Yehuda HaNasi). -/
namespace Talmud.HarlotsHireAndTheMaidservantDeal
open Catalog

def words : List String := ["מתני׳", "ואיזהו", "אתנן", "האומר", "לזונה", "הוליך", "טלה", "זה", "בשכרך", "אפי'", "הן", "ק'", "כולן", "אסורין", "וכן", "האומר", "לחבירו", "הוליך", "טלה", "זה", "ותלין", "שפחתך", "אצל", "עבדי", "רבי", "(מאיר)", "אומר", "אינו", "אתנן", "וחכמים", "אומרים", "אתנן"]

abbrev forbidden (n i : Nat) : Bool := decide (i < n)
abbrev isHire (p : Person) (maidDeal : Bool) : Bool := if p = «rabi» then !maidDeal else true

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 24).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 5 = ["אפי'", "הן", "ק'", "כולן", "אסורין"]) ∧
    (∀ i, i < 100 → forbidden 100 i = true) := by
  refine ⟨by decide, ?_⟩
  intro i h; simp [forbidden, h]

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 26).take 6 = ["אומר", "אינו", "אתנן", "וחכמים", "אומרים", "אתנן"]) ∧
    (isHire «rabi» true = false ∧ isHire «rabi» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarlotsHireAndTheMaidservantDeal
