import VerifiedTalmud.Catalog
/-! 2:6:4–5. Start from the six the verse names, remove one and rebuild it. The flags mark a large walled city and a small town. Only what is neither qualifies. -/
namespace Talmud.RefugeCitiesMiddleSize
open Catalog

def paragraph4 : List String := ["נָפְלָה", "אַחַת", "מֵהֶן", "בּוֹנִין", "אוֹתָהּ", "מֵאוֹתוֹ", "הַשֵּׁבֶט.", "וּמְנַיִין", "אַף", "בִּשְׁאָר", "כָּל", "הַשְּׁבָטִים.", "תַּלְמוּד", "לוֹמַר", "שֵׁשׁ.", "שֶׁיְּהוּ", "מְכוּוָּנוֹת", "וְקוֹלְטוֹת", "כָּרִאשׁוֹנוֹת."]
def paragraph5 : List String := ["הֶעָרִים", "הַלֵּילוּ", "אֵין", "בּוֹנִין", "אוֹתָם", "לֹא", "כְרָכִים", "גְּדוֹלִים", "וְלֹא", "עֲיָירוֹת", "קְטַנּוֹת", "אֶלָּא", "בֵינוֹנִיּוֹת.", "אֵין", "בּוֹנִין", "אוֹתָהּ", "אֶלָּא", "עַל", "הַשּׁוּק.", "אִם", "אֵין", "שָׁם", "שׁוּק", "עוֹשִׂין", "לְשָׁם", "שׁוּק.", "אֵין", "בּוֹנִין", "אוֹתָם", "אֶלָּא", "עַל", "הַמַּיִם.", "אִם", "אֵין", "שָׁם", "מַיִם", "מְבִיאִין", "לְשָׁם", "מַיִם.", "נִתְמָעֲטוּ", "דִיּוּרֵיהֶן", "מְבִיאִין", "אֲחֵרִים", "תַּחְתֵּיהֶן.", "אִם", "אֵין", "שָׁם", "אוֹכְלוֹסִין", "מְבִיאִין", "לְשָׁם", "כֹּהֲנִים", "לְוִיִים", "וְיִשְׂרְאֵלִים."]

def words : List String := paragraph4 ++ paragraph5
abbrev suitable (large small : Bool) := !large && !small

theorem textualCase (n : Nat) :
    ((words.drop 12).take 3 = ["תַּלְמוּד", "לוֹמַר", "שֵׁשׁ."]) ∧
    (n = 6 → n - 1 + 1 = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l s : Bool) :
    ((words.drop 30).take 2 = ["אֶלָּא", "בֵינוֹנִיּוֹת."]) ∧
    (suitable l s = true ↔ l = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.RefugeCitiesMiddleSize
