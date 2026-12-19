import VerifiedTalmud.Catalog
/-! 8:2:1. Clothed from spoil. No mercy. -/
namespace Talmud.ClothedFromTheSpoil
open Catalog

def words : List String := ["משנה:", "כְּמָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "וַיָּקוּמוּ", "הָאֲנָשִׁים", "אֲשֶׁר", "נִקְּבוּ", "בְשֵׁמוֹת", "וַיַּחֲזִיקוּ", "בַשִׁבְיָה", "וְכָל", "מַעֲרוּמֵיהֶם", "הִלְבִּישׁוּ", "מִן", "הַשָּׁלָל.", "עַל", "אוֹיְבֵיכֶם", "אַתֶּם", "הוֹלְכִים", "שֶׁאִם", "תִּפְּלוּ", "בְיָדָם", "אֵין", "מְרַחֲמִין", "עֲלֵיכֶם."]

abbrev mercy4262 : Bool := false

theorem textualCase  :
    ((words.drop 11).take 5 = ["וְכָל", "מַעֲרוּמֵיהֶם", "הִלְבִּישׁוּ", "מִן", "הַשָּׁלָל."]) ∧
    (mercy4262 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["שֶׁאִם", "תִּפְּלוּ", "בְיָדָם", "אֵין", "מְרַחֲמִין", "עֲלֵיכֶם."]) ∧
    (mercy4262 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClothedFromTheSpoil
