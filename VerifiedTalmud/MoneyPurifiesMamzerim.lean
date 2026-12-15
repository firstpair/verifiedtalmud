import VerifiedTalmud.Catalog
/-! 71a:1–2. The first flag marks the tribe of Levi, the second that the verse names it (“he shall purify the sons of Levi”). When God clarifies the lineage of the tribes, Levi is purified first. The first flag marks a family that has assimilated, the second that its flaw is known. Rabbi Yehoshua ben Levi says money purifies mamzerim, and Rabbi Yitzḥak explains that God’s righteousness is that an assimilated family stays assimilated. Plain Rabbi Yitzḥak is taken as the catalog’s rabbi-yitzhak. -/
namespace Talmud.MoneyPurifiesMamzerim
open Catalog

def paragraph1 : List String := ["מטהר", "שבטים", "שבטו", "של", "לוי", "מטהר", "תחילה", "שנא'", "(מלאכי", "ג,", "ג)", "וישב", "מצרף", "ומטהר", "כסף", "וטיהר", "את", "בני", "לוי", "וזיקק", "אותם", "כזהב", "וככסף", "והיו", "לי\"י", "מגישי", "מנחה", "בצדקה"]
def paragraph2 : List String := ["אמר", "רבי", "יהושע", "בן", "לוי", "כסף", "מטהר", "ממזרים", "שנאמר", "וישב", "מצרף", "ומטהר", "כסף", "מאי", "מגישי", "מנחה", "בצדקה", "א\"ר", "יצחק", "צדקה", "עשה", "הקב\"ה", "עם", "ישראל", "שמשפחה", "שנטמעה", "נטמעה"]

def words : List String := paragraph1 ++ paragraph2
abbrev purifiedFirst (levi named : Bool) : Bool := levi && named
abbrev singledOut (assimilated known : Bool) : Bool := known && !assimilated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 29).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 46).take 1 = ["יצחק"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 5 = ["שבטו", "של", "לוי", "מטהר", "תחילה"]) ∧
    (purifiedFirst true n = n ∧ purifiedFirst false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 33).take 3 = ["כסף", "מטהר", "ממזרים"] ∧
     (words.drop 52).take 3 = ["שמשפחה", "שנטמעה", "נטמעה"]) ∧
    (singledOut true k = false ∧ singledOut false k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MoneyPurifiesMamzerim
