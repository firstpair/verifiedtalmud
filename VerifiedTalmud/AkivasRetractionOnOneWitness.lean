import VerifiedTalmud.Catalog
/-! 6:2:3. For a single witness, Rabbi Akiva and Rabbi Tarfon initially differ only over loss of the marriage settlement. The only change between the two stages of this comparison is Rabbi Akiva’s financial ruling. In particular neither teacher changes position on the other consequence. -/
namespace Talmud.AkivasRetractionOnOneWitness
open Catalog

def words : List String := ["מַתְנִיתָא", "מִשֶׁהוֹדָה", "רִבִּי", "עֲקִיבָה", "לְרִבִּי", "טַרְפוֹן.", "דְּתַנֵּי.", "רִבִּי", "טַרְפוֹן", "אוֹמֵר.", "עֵד", "אֶחָד", "נֶאֱמָן", "לְטַמְאוֹתָהּ", "וְאֵין", "עֵד", "אֶחָד", "נֶאֱמָן", "לְהַפְסִידָהּ", "מִכְּתוּבָּתָהּ.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "כְּשֵׁם", "שֶׁעֵד", "אֶחָד", "נֶאֱמָן", "לְטַמּוֹתָהּ.", "כֵּן", "עֵד", "אֶחָד", "נֶאֱמָן", "לְהַפְסִידָהּ", "מִכְּתוּבָּתָהּ.", "אָמַר", "לוֹ", "רִבִּי", "טַרְפוֹן.", "אֵיכָן", "מָצִינוּ", "עֵד", "אֶחָד", "בְּמָמוֹן", "כְּלוּם.", "אָמַר", "לוֹ", "רִבִּי", "עֲקִיבָה.", "וְאֵיכָן", "מָצִינוּ", "עֵד", "אֶחָד", "בְּאֵשֶׁת", "אִישׁ", "כְּלוּם.", "אֶלָּא", "כְּשֵׁם", "שֶׁעֵד", "אֶחָד", "נֶאֱמָן", "לְטַמּוֹתָהּ.", "כָּךְ", "עֵד", "אֶחָד", "נֶאֱמָן", "לְהַפְסִידָהּ", "מִכְּתוּבָּתָהּ.", "חָזַר", "רִבִּי", "עֲקִיבָה", "לִהְיוֹת", "שׁוֹנֶה", "כְרִבִּי", "טַרְפוֹן."]

def sufficient (p : Person) (late financial : Bool) := decide (p = «rabbi-tarfon» ∨ p = «rabbi-akiva») && (!financial || (decide (p = «rabbi-akiva») && !late))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 7).take 2 = ["רִבִּי", "טַרְפוֹן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 10).take 10 = ["עֵד", "אֶחָד", "נֶאֱמָן", "לְטַמְאוֹתָהּ", "וְאֵין", "עֵד", "אֶחָד", "נֶאֱמָן", "לְהַפְסִידָהּ", "מִכְּתוּבָּתָהּ."] ∧
     (words.drop 28).take 6 = ["כֵּן", "עֵד", "אֶחָד", "נֶאֱמָן", "לְהַפְסִידָהּ", "מִכְּתוּבָּתָהּ."]) ∧
    (sufficient «rabbi-akiva» false f ≠ sufficient «rabbi-tarfon» false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Person) (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 67).take 7 = ["חָזַר", "רִבִּי", "עֲקִיבָה", "לִהְיוֹת", "שׁוֹנֶה", "כְרִבִּי", "טַרְפוֹן."]) ∧
    (sufficient p false f ≠ sufficient p true f ↔ p = «rabbi-akiva» ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «rabbi-akiva»
  · subst p
    cases f <;> decide
  · simp [sufficient,h]

end Talmud.AkivasRetractionOnOneWitness
