import VerifiedTalmud.Catalog
/-! 1:4:1. Restrict the test to a dovecote ladder. Moving between dovecotes divides the schools, while tilting between windows does not. Model physical designation before the day as sufficient for both schools. The House of Hillel also accepts naming the particular birds. -/
namespace Talmud.TheDovecoteLadderAndPriorDesignation
open Catalog

def words : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵין", "מוֹלִיכִין", "אֶת", "הַסּוּלָּם", "מִשּׁוֹבָךְ", "לְשׁוֹבָךְ", "אֲבָל", "מַטֵּהוּ", "מְחַלּוֹן", "לְחַלּוֹן.", "וּבֵית", "הִלֵּל", "מַתִּירִין.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "לֹא", "יִטּוֹל", "אֶלָּא", "אִם", "כֵּן", "נִעְנַע", "מִבְּעוֹד", "יוֹם.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "עוֹמֵד", "וְאוֹמֵר", "זֶה", "וָזֶה", "אֲנִי", "נוֹטֵל:"]

abbrev ladder1008 (hillel transfer : Bool) := hillel || !transfer
abbrev select1008 (hillel moved named : Bool) := moved || (hillel && named)

theorem textualCase (t : Bool) :
    ((words.drop 4).take 10 = ["אֵין", "מוֹלִיכִין", "אֶת", "הַסּוּלָּם", "מִשּׁוֹבָךְ", "לְשׁוֹבָךְ", "אֲבָל", "מַטֵּהוּ", "מְחַלּוֹן", "לְחַלּוֹן."] ∧
     (words.drop 14).take 3 = ["וּבֵית", "הִלֵּל", "מַתִּירִין."]) ∧
    (ladder1008 true t ≠ ladder1008 false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m n : Bool) :
    ((words.drop 20).take 8 = ["לֹא", "יִטּוֹל", "אֶלָּא", "אִם", "כֵּן", "נִעְנַע", "מִבְּעוֹד", "יוֹם."] ∧
     (words.drop 31).take 6 = ["עוֹמֵד", "וְאוֹמֵר", "זֶה", "וָזֶה", "אֲנִי", "נוֹטֵל:"]) ∧
    (select1008 true m n ≠ select1008 false m n ↔ m = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases n <;> decide

end Talmud.TheDovecoteLadderAndPriorDesignation
