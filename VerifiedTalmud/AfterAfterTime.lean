import VerifiedTalmud.Catalog
/-! 2:3:2. Number the stages in order. Stage 1 is the time needed to reach for the cloth under the pillow; stage 2 is anything later. -/
namespace Talmud.AfterAfterTime
open Catalog

def words : List String := ["הלכה:", "אֵיזֶהוּ", "לְאַחַר", "זְמָן", "כול׳.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אֵין", "זֶה", "אַחַר", "זְמָן", "אֶלָּא", "אַחַר", "אַחַר", "זְמָן.", "וְאֵיזֶהוּ", "לְאַחַר", "זְמָן.", "כְּדֵי", "שֶׁתִּפְשׁוֹט", "אֶת", "יָדָהּ", "וְתִיטּוֹל", "אֶת", "הָעִד", "מִתַּחַת", "הַכָּר.", "אֲבָל", "אַחַר", "אַחַר", "זְמָן", "בַּעֲלָהּ", "טָהוֹר."]

abbrev husbandPure (stage : Nat) : Bool := decide (2 ≤ stage)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 6).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 10).take 8 = ["אֵין", "זֶה", "אַחַר", "זְמָן", "אֶלָּא", "אַחַר", "אַחַר", "זְמָן."]) ∧
    (a = 1 → b = a + 1 → b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 30).take 6 = ["אֲבָל", "אַחַר", "אַחַר", "זְמָן", "בַּעֲלָהּ", "טָהוֹר."]) ∧
    (husbandPure 2 = true ∧ husbandPure 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterAfterTime
