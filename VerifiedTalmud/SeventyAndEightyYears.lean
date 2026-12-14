import VerifiedTalmud.Catalog
/-! 2:1:7. Take seventy and eighty from the paragraph. Barzilai gives his age as eighty. -/
namespace Talmud.SeventyAndEightyYears
open Catalog

def words : List String := ["לְשִׁבְעִים", "מִיתָה", "שֶׁלְחִיבָּה.", "יְמֵי", "שְׁנוֹתֵינוּ", "בָהֶם", "שִׁבְעִים", "שָׁנָה.", "לִשְׁמוֹנִים", "מִיתָה", "שֶׁלְזִקְנָה.", "שֶׁנֶּאֱמַר", "וְאִם", "בִּגְבוּרוֹת", "שְׁמוֹנִים", "שָׁנָה.", "וְכֵן", "בַּרְזִילַיי", "אוֹמֵר", "לְדָוִד", "בֶּן", "שְׁמוֹנִים", "שָׁנָה", "אָנֹכִי", "הַיּוֹם", "הֲאֵדַע", "בֵּין", "טוֹב", "לְרָע."]

def inPassage (p : Person) : Bool :=
  if p = «barzilai-the-giladi» then decide ((words.drop 17).take 1 = ["בַּרְזִילַיי"]) else
  if p = «king-david» then decide ((words.drop 19).take 1 = ["לְדָוִד"]) else
  false

theorem textualCase (love old : Nat) :
    (inPassage «barzilai-the-giladi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 0).take 3 = ["לְשִׁבְעִים", "מִיתָה", "שֶׁלְחִיבָּה."]) ∧
    (love = 70 → old = 80 → old - love = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (age : Nat) :
    (inPassage «barzilai-the-giladi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 20).take 5 = ["בֶּן", "שְׁמוֹנִים", "שָׁנָה", "אָנֹכִי", "הַיּוֹם"]) ∧
    (age = 80 → age - 70 = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeventyAndEightyYears
