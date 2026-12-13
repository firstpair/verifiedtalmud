import VerifiedTalmud.Catalog
/-! 1:2:29. The first formula immediately follows Nisan and the second immediately follows Tishrei. The two short answers echo the respective conditional verbs. Their order distinguishes the two objections. -/
namespace Talmud.RabbiRavCalendarParallels
open Catalog

def words : List String := ["אֵין", "מְעַבְּרִין", "קוֹדֶם", "רֹאשׁ", "הַשָּׁנָה", "וְאִם", "עִיבְּרוּהָ", "אֵינָהּ", "מְעוּבֶּרֶת.", "אֲבָל", "מִפְּנֵי", "הַדּוֹחַק", "מְעַבְּרִין", "אַחַר", "רֹאשׁ", "הַשָּׁנָה", "מִיָּד.", "אַף", "עַל", "פִּי", "כֵן", "אֵינוֹ", "מְעוּבָּר", "אֶלָּא", "אֲדָר.", "רִבִּי", "אוֹמֵר.", "נִיסָן", "לֹא", "נִתְעַבֵּר", "מִיָּמָיו.", "וְהָתַנִּינָן.", "אִם", "בָא", "הַחֹדֶשׁ", "בִּזְמַנּוֹ.", "אִם", "בָּא.", "לֹא", "בָא.", "רַב", "אָמַר.", "תִּשְׁרֵי", "לֹא", "נִתְעַבֵּר", "מִיָּמָיו.", "וְהָתַנִּינָן.", "אִם", "הָיָה", "הַחֹדֶשׁ", "מְעוּבָּר.", "אִם", "הָיָה.", "לֹא", "הָיָה."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 28).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 25).take 1 = ["רִבִּי"]) else
  if p = «rav» then decide ((words.drop 40).take 1 = ["רַב"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 3 = ["רִבִּי", "אוֹמֵר.", "נִיסָן"] ∧
     (words.drop 40).take 3 = ["רַב", "אָמַר.", "תִּשְׁרֵי"]) ∧
    (hits = [28, 43]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 4 = ["אִם", "בָּא.", "לֹא", "בָא."] ∧
     (words.drop 51).take 4 = ["אִם", "הָיָה.", "לֹא", "הָיָה."]) ∧
    (hits.headD 0 < 36 ∧ 36 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 51) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiRavCalendarParallels
