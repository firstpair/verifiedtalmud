import VerifiedTalmud.Catalog
/-! 1:1:1. Assign the fifteenth to cities walled since Joshua, the fourteenth to ordinary towns, and the earlier of the fourteenth or the relevant gathering day to villages. Under this convention only the walled category can give the fifteenth. Allowing gathering days from eleven through fourteen, every stated date is attained and no other date is possible. This describes the range across cases, without deciding the gathering day for any calendar year. -/
namespace Talmud.JoshuaAndTheFiveDatesForReading
open Catalog

def words : List String := ["משנה:", "מְגִילָּה", "נִקְרֵאת", "בְּאַחַד", "עָשָׂר", "בִּשְׁנֵים", "עָשָׂר", "בִּשְׁלשָׁה", "עָשָׂר", "בְּאַרְבָּעָה", "עָשָׂר", "בַּחֲמִשָּׁה", "עָשָׂר", "לֹא", "פָּחוֹת", "וְלֹא", "יֶתֵר.", "כַּרַכִּים", "הַמּוּקָּפִין", "חוֹמָה", "מִימוֹת", "יְהוֹשֻׁעַ", "בִּן", "נוּן", "קוֹרִין", "בַּחֲמִשָּׁה", "עָשָׂר.", "כְּפָרִים", "וַעֲיָירוֹת", "גְּדוֹלוֹת", "קוֹרִין", "בְּאַרְבָּעָה", "עָשָׂר", "אֶלָּא", "שֶׁהַכְּפָרִים", "מַקְדִּימִין", "לְיוֹם", "הַכְּנִיסָה:"]

def date (walled village : Bool) (assembly : Nat) := if walled then 15 else if village then min 14 assembly else 14

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 21).take 3 = ["יְהוֹשֻׁעַ", "בִּן", "נוּן"]) else
  false

theorem textualCase (w v : Bool) (d : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 3).take 10 = ["בְּאַחַד", "עָשָׂר", "בִּשְׁנֵים", "עָשָׂר", "בִּשְׁלשָׁה", "עָשָׂר", "בְּאַרְבָּעָה", "עָשָׂר", "בַּחֲמִשָּׁה", "עָשָׂר"] ∧
     (words.drop 17).take 7 = ["כַּרַכִּים", "הַמּוּקָּפִין", "חוֹמָה", "מִימוֹת", "יְהוֹשֻׁעַ", "בִּן", "נוּן"] ∧
     (words.drop 33).take 5 = ["אֶלָּא", "שֶׁהַכְּפָרִים", "מַקְדִּימִין", "לְיוֹם", "הַכְּנִיסָה:"]) ∧
    (date w v d = 15 ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases v <;> simp [date] <;> omega

theorem consequence (n : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 13).take 4 = ["לֹא", "פָּחוֹת", "וְלֹא", "יֶתֵר."] ∧
     (words.drop 27).take 6 = ["כְּפָרִים", "וַעֲיָירוֹת", "גְּדוֹלוֹת", "קוֹרִין", "בְּאַרְבָּעָה", "עָשָׂר"] ∧
     (words.drop 35).take 3 = ["מַקְדִּימִין", "לְיוֹם", "הַכְּנִיסָה:"]) ∧
    ((∃ w v d, 11 ≤ d ∧ d ≤ 14 ∧ date w v d = n) ↔ 11 ≤ n ∧ n ≤ 15) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨w,v,d,h,k,r⟩; cases w <;> cases v <;> simp [date] at r <;> omega
  · intro h; by_cases e : n = 15
    · exact ⟨true,false,11,by decide,by decide,e.symm⟩
    · exact ⟨false,true,n,by omega,by omega,by simp [date]; omega⟩

end Talmud.JoshuaAndTheFiveDatesForReading
