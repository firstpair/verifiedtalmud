import VerifiedTalmud.Catalog
/-! 3:3:6. The flags mark a Sabbath, festival or intermediate day and penning as a favor. On those days nothing is allowed, even as a favor. Days are numbered 0 for the Sabbath, 1 for a festival and 2 for intermediate days; payment 0 for a favor, 1 for food and 2 for wages. Each day allows payment up to its own level. -/
namespace Talmud.PenningFlocksOnHolyDays
open Catalog

def words : List String := ["אֵין", "מְדַיְירִין", "לֹא", "בְשַׁבָּתוֹת", "וְלֹא", "בְיָמִים", "טוֹבִים", "וְלֹא", "בְחוֹלוֹ", "שֶׁל", "מוֹעֵד", "אֲפִילוּ", "בְטוֹבָה", "וְאֵינוֹ", "רַשַּׁאי", "לְהוֹשִׁיב", "שׁוֹמֵר", "וְלֹא", "לְנָעֵר", "אֶת", "הַצֹּאן", "וְאִם", "בָּאוּ", "מֵאֵילֵיהֶן", "אֵין", "מְסַיְיעִין", "אוֹתָן.", "וְאִם", "הָיוּ", "עוֹשִׂין", "עִמּוֹ", "בְשַׁבָּתוֹת", "וּבְיָמִים", "טוֹבִים", "הוּא", "רַשַּׁאי", "לְהוֹשִׁיב", "שׁוֹמֵר", "וּלְנָעֵר", "אֶת", "הַצֹּאן.", "וְאִם", "בָּאוּ", "מֵאֵילֵיהֶן", "מְסַיְיעִין", "אוֹתָן.", "תַּנֵּי", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "בַּשַּׁבָּת", "מְדַיְירִין", "בְּטוֹבָה.", "וּבְיוֹם", "טוֹב", "בִּמְזוֹנוֹת.", "וּבְחוֹלוֹ", "שֶׁל", "מוֹעֵד", "אֲפִילוּ", "בְשָׂכָר."]

abbrev anonymousAllows (holyDay goodwill : Bool) := !holyDay
abbrev rsgAllows (day payment : Nat) : Bool := decide (payment ≤ day)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 46).take 5 = ["תַּנֵּי", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 13 = ["אֵין", "מְדַיְירִין", "לֹא", "בְשַׁבָּתוֹת", "וְלֹא", "בְיָמִים", "טוֹבִים", "וְלֹא", "בְחוֹלוֹ", "שֶׁל", "מוֹעֵד", "אֲפִילוּ", "בְטוֹבָה"]) ∧
    (anonymousAllows true g = false ∧ anonymousAllows false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 52).take 11 = ["בַּשַּׁבָּת", "מְדַיְירִין", "בְּטוֹבָה.", "וּבְיוֹם", "טוֹב", "בִּמְזוֹנוֹת.", "וּבְחוֹלוֹ", "שֶׁל", "מוֹעֵד", "אֲפִילוּ", "בְשָׂכָר."]) ∧
    (rsgAllows 0 0 = true ∧ rsgAllows 0 1 = false ∧ rsgAllows 1 1 = true ∧ rsgAllows 1 2 = false ∧ rsgAllows 2 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PenningFlocksOnHolyDays
