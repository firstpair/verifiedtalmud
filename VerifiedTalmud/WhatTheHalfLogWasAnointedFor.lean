import VerifiedTalmud.Catalog
/-! 88b:3. The first flag marks water that is already holy, the second loaves consecrated by slaughter. Rabbi (Rabbi Yehuda HaNasi) asks: the sota’s water is called holy water, so it needs no vessel to consecrate it. The flags are as above. The loaves of the thanks offering are consecrated by the slaughter of the offering, not by a vessel, so that use also leaves the anointing unexplained. -/
namespace Talmud.WhatTheHalfLogWasAnointedFor
open Catalog

def words : List String := ["חצי", "לוג", "מה", "היה", "משמש:", "יתיב", "רבי", "וקא", "קשיא", "ליה", "חצי", "לוג", "למה", "נמשח", "אי", "סוטה", "וכי", "חולין", "הוא", "דצריכי", "לקדושי", "(במדבר", "ה,", "יז)", "מים", "קדושים", "כתיב", "אי", "תודה", "לחמי", "תודה", "בשחיטת", "תודה", "הוא", "דקדשי"]

abbrev needsVessel (alreadyHoly consecratedBySlaughter : Bool) : Bool := !alreadyHoly && !consecratedBySlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 3 = ["יתיב", "רבי", "וקא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 7 = ["אי", "סוטה", "וכי", "חולין", "הוא", "דצריכי", "לקדושי"]) ∧
    (needsVessel true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 8 = ["אי", "תודה", "לחמי", "תודה", "בשחיטת", "תודה", "הוא", "דקדשי"]) ∧
    (needsVessel false true = false ∧ needsVessel false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WhatTheHalfLogWasAnointedFor
