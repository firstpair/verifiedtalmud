import VerifiedTalmud.Catalog
/-! 3:5:6. The flags say whether each of the two associated occasions is frequent. Rebbi Jehudah pairs the frequent with the frequent. Rebbi Jehudah of the mishna is the Tanna Rabbi Yehuda bar Il‘ai. The infrequent goes with the infrequent; frequent and infrequent are not paired. -/
namespace Talmud.FrequentWithFrequentShofarOrder
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "טַעֲמֵיהּ", "דְּרִבִּי", "יְהוּדָה", "כְּדֵי", "לִיתֵּן", "אֶת", "הַמָּצאוּי", "עַל", "הַמָּצאוּי", "וְאֶת", "שֶׁאֵינוֹ", "מָצאוּי", "עַל", "שֶׁאֵינוֹ", "מָצוּי."]

abbrev paired (frequentA frequentB : Bool) : Bool := frequentA == frequentB

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["טַעֲמֵיהּ", "דְּרִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["כְּדֵי", "לִיתֵּן", "אֶת", "הַמָּצאוּי", "עַל", "הַמָּצאוּי"]) ∧
    (paired true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 5 = ["וְאֶת", "שֶׁאֵינוֹ", "מָצאוּי", "עַל", "שֶׁאֵינוֹ"]) ∧
    (paired false false = true ∧ paired true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FrequentWithFrequentShofarOrder
