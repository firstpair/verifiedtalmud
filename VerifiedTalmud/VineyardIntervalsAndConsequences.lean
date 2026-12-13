import VerifiedTalmud.Catalog
/-! 4:6:3. Rabbi Zeira cites eight and sixteen cubits. Rabbi Elazar also uses four. The distance from eight to sixteen is twice the distance from four to eight. Both interiors prohibit planting. Only the lower interval entails the additional consequence. Away from the endpoints, the eight-cubit divide separates them uniquely. -/
namespace Talmud.VineyardIntervalsAndConsequences
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לָעְזָר", "הֶחֱמִירוּ", "תוֹכוֹ", "יוֹתֵר", "מֵחוּצָה", "לוֹ.", "אָמַר", "רִבִּי", "זְעִירָא", "עַד", "דַּאֲנָא", "תַמָּן", "קִיְימַנְתָּהּ", "תּוֹכוֹ", "שְׁמוֹנֶה", "חוּצָה", "לוֹ", "שֵׁשׁ", "עֶשְׂרֵה.", "אָמַר", "רִבִּי", "לָעְזָר", "מֵאַרְבַּע", "אַמּוֹת", "וְעַד", "שְׁמוֹנֶה", "אָסוּר", "וּמְקַדֵּשׁ.", "מִשְּׁמוֹנֶה", "וְעַד", "שֵׁשׁ", "עֶשְׂרֵה", "אָסוּר", "וְאֵינוֹ", "מְקַדֵּשׁ."]

def first (n : Nat) := 4 < n ∧ n < 8
def second (n : Nat) := 8 < n ∧ n < 16

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 6 = ["תּוֹכוֹ", "שְׁמוֹנֶה", "חוּצָה", "לוֹ", "שֵׁשׁ", "עֶשְׂרֵה."] ∧
     (words.drop 24).take 6 = ["מֵאַרְבַּע", "אַמּוֹת", "וְעַד", "שְׁמוֹנֶה", "אָסוּר", "וּמְקַדֵּשׁ."]) ∧
    (a = 4 → b = 8 → c = 16 → c-b = 2*(b-a)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 6 = ["מֵאַרְבַּע", "אַמּוֹת", "וְעַד", "שְׁמוֹנֶה", "אָסוּר", "וּמְקַדֵּשׁ."] ∧
     (words.drop 30).take 7 = ["מִשְּׁמוֹנֶה", "וְעַד", "שֵׁשׁ", "עֶשְׂרֵה", "אָסוּר", "וְאֵינוֹ", "מְקַדֵּשׁ."]) ∧
    (4 < n → n < 16 → n ≠ 8 → (first n ∨ second n) ∧ ¬(first n ∧ second n)) := by
  refine ⟨by decide, ?_⟩
  unfold first second
  omega

end Talmud.VineyardIntervalsAndConsequences
