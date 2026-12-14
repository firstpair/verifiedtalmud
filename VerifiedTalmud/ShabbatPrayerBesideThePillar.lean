import VerifiedTalmud.Catalog
/-! 27b:11. Five tellers are named: Rabbi Zeira, Rabbi Asi, Rabbi Elazar, Rabbi Ḥanina and Rav; four handovers link them. Rabbi Elazar is taken as Rabbi Elazar ben Pedat and Rabbi Ḥanina as Rabbi Ḥanina bar Ḥama. The flags mark that he prayed the Shabbat prayer and that he did so before nightfall on Friday. Both together make the early acceptance of Shabbat that Rav reports. -/
namespace Talmud.ShabbatPrayerBesideThePillar
open Catalog

def words : List String := ["אמר", "ר'", "זירא", "אמר", "רבי", "אסי", "אמר", "ר'", "אלעזר", "א\"ר", "חנינא", "אמר", "רב", "בצד", "עמוד", "זה", "התפלל", "ר'", "ישמעאל", "בר'", "יוסי", "של", "שבת", "בערב", "שבת"]

abbrev relays (speakers : Nat) : Nat := speakers - 1
abbrev earlyShabbat (shabbatPrayer beforeNight : Bool) : Bool := shabbatPrayer && beforeNight

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 4 = ["זירא", "אמר", "רבי", "אסי"]) else
  if p = «rabbi-assi» then decide ((words.drop 3).take 3 = ["אמר", "רבי", "אסי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 1 = ["אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 3 = ["חנינא", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "בצד"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 18).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 0).take 6 = ["אמר", "ר'", "זירא", "אמר", "רבי", "אסי"]) ∧
    (s = 5 → relays s = 4) := by
  refine ⟨by decide, ?_⟩
  unfold relays
  omega

theorem consequence (p b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 21).take 4 = ["של", "שבת", "בערב", "שבת"]) ∧
    (earlyShabbat p b = true ↔ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.ShabbatPrayerBesideThePillar
