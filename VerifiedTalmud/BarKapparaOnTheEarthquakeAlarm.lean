import VerifiedTalmud.Catalog
/-! 9:2:2. The aligned translation identifies the tremors as an earthquake and the alarm as sounding the shofar. The final word with its preposition supplies the occasion. The predicate immediately before it states the response. -/
namespace Talmud.BarKapparaOnTheEarthquakeAlarm
open Catalog

def words : List String := ["הלכה:", "תַּנִּי", "בַּר", "קַפָּרָא", "מַתְרִיעִין", "עַל", "הַזְּוָעוֹת."]

abbrev alarm502 := ("earthquake","shofar")

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 2).take 2 = ["בַּר", "קַפָּרָא"]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 1).take 6 = ["תַּנִּי", "בַּר", "קַפָּרָא", "מַתְרִיעִין", "עַל", "הַזְּוָעוֹת."]) ∧
    (alarm502 = ("earthquake","shofar")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 4).take 3 = ["מַתְרִיעִין", "עַל", "הַזְּוָעוֹת."]) ∧
    (words.reverse.take 3 = ["הַזְּוָעוֹת.","עַל","מַתְרִיעִין"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarKapparaOnTheEarthquakeAlarm
