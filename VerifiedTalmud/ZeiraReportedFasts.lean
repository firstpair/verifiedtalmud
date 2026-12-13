import VerifiedTalmud.Catalog
/-! 2:12:5. For Rabbi Zeira the smaller report is one third of the larger. Any increasing pair drawn from these alternatives has that ratio and differs by six hundred. Before Rabbi Yaakov bar Aḥa’s instructions the count is uncertain. Three hundred is the sharp common lower bound for either report. -/
namespace Talmud.ZeiraReportedFasts
open Catalog

def words : List String := ["מִילֵּיהוֹן", "דְּרַבָּנִן", "אָמְרֵי.", "בָּטְלָה", "מְגִילַּת", "תַּעֲנִית.", "רִבִּי", "יוֹנָתָן", "צִיֵים", "כָּל", "עֲרוּבַת", "רֵישׁ", "שַׁתָּא.", "רִבִּי", "אָבוּן", "צִיֵים", "כָּל", "עֲרוּבַת", "שׁוּבָא.", "רִבִּי", "זְעוּרָה", "צָם", "תְּלַת", "מָאוָון", "צוֹמִין.", "וְאִית", "דְּאָמְרֵי.", "תְּשַׁע", "מָאוָון.", "וְלֹא", "חָשׁ", "לִמְגִילַּת", "תַּעֲנִית.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "מְפַקֵּד", "לְסִפְרַיָּא.", "אִין", "אֲתַת", "אִיתָא", "מִישְּׁאֲלִינְכוֹן.", "אוֹמְרוּן", "לָהּ.", "בַּכֹּל", "מִתְעַנִּין.", "חוּץ", "מִשַּׁבָּתוֹת", "וְיָמִים", "טוֹבִים", "וְרָאשֵׁי", "חָדָשִׁים", "וְחוֹלוֹ", "שֶׁלְמוֹעֵד", "וַחֲנוּכָּה", "וּפוּרִים."]

def reported (n : Nat) := n = 300 ∨ n = 900

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 19).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 33).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 19).take 10 = ["רִבִּי", "זְעוּרָה", "צָם", "תְּלַת", "מָאוָון", "צוֹמִין.", "וְאִית", "דְּאָמְרֵי.", "תְּשַׁע", "מָאוָון."]) ∧
    (reported a → reported b → a < b → b = 3 * a ∧ b - a = 600) := by
  refine ⟨by decide, ?_⟩
  unfold reported
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 25).take 8 = ["וְאִית", "דְּאָמְרֵי.", "תְּשַׁע", "מָאוָון.", "וְלֹא", "חָשׁ", "לִמְגִילַּת", "תַּעֲנִית."] ∧
     (words.drop 33).take 6 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "מְפַקֵּד", "לְסִפְרַיָּא."]) ∧
    ((∀ x, reported x → n ≤ x) ↔ n ≤ 300) := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact fun h => h 300 (Or.inl rfl)
  · intro h x hx
    unfold reported at hx
    omega

end Talmud.ZeiraReportedFasts
